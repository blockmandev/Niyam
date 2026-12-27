const std = @import("std");
const options = @import("options");

fn parse(s: []const u8) ?u64 {
    if (s.len == 0 or s.len > 20) return null;
    var x: u64 = 0;
    for (s) |c| {
        if (c < '0' or c > '9') return null;
        const m = @mulWithOverflow(x, 10);
        if (m[1] != 0) return null;
        const a = @addWithOverflow(m[0], @as(u64, c - '0'));
        if (a[1] != 0) return null;
        x = a[0];
    }
    return x;
}
fn compute(x: u64) ?u64 {
    return switch (options.workload) {
        1 => if (x < std.math.maxInt(u64)) x + 1 else null,
        2 => if (x <= std.math.maxInt(u32)) x * x else null,
        3 => if (x >= 10 and x <= 100) (x - 10) * 2 else null,
        else => unreachable,
    };
}
fn run() u8 {
    var args = std.process.args();
    _ = args.next();
    const s = args.next() orelse return 2;
    if (args.next() != null) return 2;
    var x = compute(parse(s) orelse return 2) orelse return 2;
    var buf: [32]u8 = undefined;
    var i: usize = buf.len - 1;
    buf[i] = '\n';
    while (true) {
        i -= 1;
        buf[i] = '0' + @as(u8, @intCast(x % 10));
        x /= 10;
        if (x == 0) break;
    }
    const n = std.posix.write(1, buf[i..]) catch return 1;
    return if (n == buf.len - i) 0 else 1;
}
pub fn main() void {
    std.process.exit(run());
}
