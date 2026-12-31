-- Append after Core.lean, Runtime.lean and Native.lean.
-- Kernel-reduced structural fixtures, independent of the Rust emitter.
namespace NiyamNativeControlFlowTests
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def withHeader (body : List Nat) : List Nat := List.replicate 176 0 ++ body

-- push true; pop rax; test rax; jz else; push 42; jmp join; push 17.
def branch (rel elseOp elseArg : Nat) : List Nat :=
  withHeader [0x6a,1,0x58,0x48,0x85,0xc0,0x0f,0x84,rel,0,0,0,
    0x6a,42,0xe9,2,0,0,0,elseOp,elseArg]

example : NiyamNative.controlFlow (branch 7 0x6a 17) 197 209 = true := rfl
-- Here all four mutations affect the untaken branch.
example : NiyamNative.controlFlow (branch 8 0x6a 17) 197 209 = false := rfl
example : NiyamNative.controlFlow (branch 10 0x6a 17) 197 209 = false := rfl
example : NiyamNative.controlFlow (branch 7 0x90 17) 197 209 = false := rfl
example : NiyamNative.controlFlow (branch 7 0x31 0xd2) 197 209 = false := rfl

-- The interpreter on the concrete taken path alone still returns 42; the
-- structural pass is essential rather than merely checking that result.
example : (NiyamNative.run (branch 7 0x31 0xd2) 197 209 128 { pc := 176 }).map
    (fun s => s.stack) = some [42] := rfl

-- Complete ELF64 fixtures binding both structural branch paths to lowered IR.
def withValidElf (body : List Nat) : List Nat :=
  let size := 176 + body.length + 1 + NiyamNative.faultStub.length
  NiyamNative.elfHeader size ++ body ++ [0x58] ++ NiyamNative.faultStub

def branchElf (rel elseOp elseArg : Nat) : List Nat :=
  withValidElf [0x6a,1,0x58,0x48,0x85,0xc0,0x0f,0x84,rel,0,0,0,
    0x6a,42,0xe9,2,0,0,0,elseOp,elseArg]

def branchCode : NiyamRuntime.Code :=
  .seq (.boolean true) (.branch (.num 42) (.num 17))

-- Valid ELF + lowered conditional passes both controlFlow and lowerMatches.
example : NiyamNative.lowerMatches (branchElf 7 0x6a 17) 197 198 branchCode = true := rfl

-- Mutating the dormant untaken else-branch literal (17 -> 18) still satisfies
-- controlFlow and the concrete taken-path interpreter, yet lowerMatches fails
-- closed because both structural branch arms must match the lowered IR plan.
example : NiyamNative.controlFlow (branchElf 7 0x6a 18) 197 198 = true := rfl
example : NiyamNative.lowerMatches (branchElf 7 0x6a 18) 197 198 branchCode = false := rfl

-- Mutating the ELF64 header (e.g. corrupting the magic byte) fails closed.
example : NiyamNative.validElfHeader (0 :: (branchElf 7 0x6a 17).drop 1) = false := rfl
example : NiyamNative.lowerMatches (0 :: (branchElf 7 0x6a 17).drop 1) 197 198 branchCode = false := rfl

-- Direct instantiation of the both-branch structural correspondence theorem
-- covering both the taken true arm (42) and the dormant false arm (17).
theorem branch_both_arms_verified :
    (∃ s', NiyamNative.Steps (branchElf 7 0x6a 17) 198
      { pc := 178, stack := [1] } s' ∧ s'.pc = 197 ∧ s'.stack = [42]) ∧
    (∃ s', NiyamNative.Steps (branchElf 7 0x6a 17) 198
      { pc := 178, stack := [0] } s' ∧ s'.pc = 197 ∧ s'.stack = [17]) := by
  have hlow : NiyamNative.matchLower (branchElf 7 0x6a 17) 198 (.branch (.num 42) (.num 17)) 178 = some 197 := rfl
  have hboth := NiyamNative.lower_branch_both_paths (branchElf 7 0x6a 17) 198 178 197 (.num 42) (.num 17) hlow
  refine ⟨?_, ?_⟩
  · exact hboth.1 [] [.num ⟨42, by decide⟩] { pc := 178, stack := [1] } rfl rfl rfl
  · exact hboth.2 [] [.num ⟨17, by decide⟩] { pc := 178, stack := [0] } rfl rfl rfl

#print axioms branch_both_arms_verified

end NiyamNativeControlFlowTests
