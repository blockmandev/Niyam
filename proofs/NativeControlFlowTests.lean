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

end NiyamNativeControlFlowTests
