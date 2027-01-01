import TableC
namespace Six
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okc32768 : Part fc tablec 34345 32768 32896 := part (by decide +kernel)
theorem okc32896 : Part fc tablec 34345 32896 33024 := part (by decide +kernel)
theorem okc33024 : Part fc tablec 34345 33024 33152 := part (by decide +kernel)
theorem okc33152 : Part fc tablec 34345 33152 33280 := part (by decide +kernel)
theorem okc33280 : Part fc tablec 34345 33280 33408 := part (by decide +kernel)
theorem okc33408 : Part fc tablec 34345 33408 33536 := part (by decide +kernel)
theorem okc33536 : Part fc tablec 34345 33536 33664 := part (by decide +kernel)
theorem okc33664 : Part fc tablec 34345 33664 33792 := part (by decide +kernel)
theorem okc33792 : Part fc tablec 34345 33792 33920 := part (by decide +kernel)
theorem okc33920 : Part fc tablec 34345 33920 34048 := part (by decide +kernel)
theorem okc34048 : Part fc tablec 34345 34048 34176 := part (by decide +kernel)
theorem okc34176 : Part fc tablec 34345 34176 34304 := part (by decide +kernel)
theorem okc34304 : Part fc tablec 34345 34304 34345 := part (by decide +kernel)
theorem chunkC32768 : Part fc tablec 34345 32768 34345 := (combine (combine (combine okc32768 (combine okc32896 okc33024)) (combine okc33152 (combine okc33280 okc33408))) (combine (combine okc33536 (combine okc33664 okc33792)) (combine (combine okc33920 okc34048) (combine okc34176 okc34304))))
end Six
