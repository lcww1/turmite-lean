import TableB
namespace Pair
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okb0 : Part fb tableb 1512 0 128 := part (by decide +kernel)
theorem okb128 : Part fb tableb 1512 128 256 := part (by decide +kernel)
theorem okb256 : Part fb tableb 1512 256 384 := part (by decide +kernel)
theorem okb384 : Part fb tableb 1512 384 512 := part (by decide +kernel)
theorem okb512 : Part fb tableb 1512 512 640 := part (by decide +kernel)
theorem okb640 : Part fb tableb 1512 640 768 := part (by decide +kernel)
theorem okb768 : Part fb tableb 1512 768 896 := part (by decide +kernel)
theorem okb896 : Part fb tableb 1512 896 1024 := part (by decide +kernel)
theorem okb1024 : Part fb tableb 1512 1024 1152 := part (by decide +kernel)
theorem okb1152 : Part fb tableb 1512 1152 1280 := part (by decide +kernel)
theorem okb1280 : Part fb tableb 1512 1280 1408 := part (by decide +kernel)
theorem okb1408 : Part fb tableb 1512 1408 1512 := part (by decide +kernel)
theorem chunkB0 : Part fb tableb 1512 0 1512 := (combine (combine (combine okb0 (combine okb128 okb256)) (combine okb384 (combine okb512 okb640))) (combine (combine okb768 (combine okb896 okb1024)) (combine okb1152 (combine okb1280 okb1408))))
end Pair
