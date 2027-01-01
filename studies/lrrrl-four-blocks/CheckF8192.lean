import TableF
namespace Four
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okf8192 : Part ff tablef 8601 8192 8320 := part (by decide +kernel)
theorem okf8320 : Part ff tablef 8601 8320 8448 := part (by decide +kernel)
theorem okf8448 : Part ff tablef 8601 8448 8576 := part (by decide +kernel)
theorem okf8576 : Part ff tablef 8601 8576 8601 := part (by decide +kernel)
theorem chunkF8192 : Part ff tablef 8601 8192 8601 := (combine (combine okf8192 okf8320) (combine okf8448 okf8576))
end Four
