import TableC
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okc65536 : Part fc tablec 65965 65536 65664 := part (by decide +kernel)
theorem okc65664 : Part fc tablec 65965 65664 65792 := part (by decide +kernel)
theorem okc65792 : Part fc tablec 65965 65792 65920 := part (by decide +kernel)
theorem okc65920 : Part fc tablec 65965 65920 65965 := part (by decide +kernel)
theorem chunkC65536 : Part fc tablec 65965 65536 65965 := (combine (combine okc65536 okc65664) (combine okc65792 okc65920))
end Five
