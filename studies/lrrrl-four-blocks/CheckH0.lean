import TableH
namespace Four
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okh0 : Part fh tableh 1107 0 128 := part (by decide +kernel)
theorem okh128 : Part fh tableh 1107 128 256 := part (by decide +kernel)
theorem okh256 : Part fh tableh 1107 256 384 := part (by decide +kernel)
theorem okh384 : Part fh tableh 1107 384 512 := part (by decide +kernel)
theorem okh512 : Part fh tableh 1107 512 640 := part (by decide +kernel)
theorem okh640 : Part fh tableh 1107 640 768 := part (by decide +kernel)
theorem okh768 : Part fh tableh 1107 768 896 := part (by decide +kernel)
theorem okh896 : Part fh tableh 1107 896 1024 := part (by decide +kernel)
theorem okh1024 : Part fh tableh 1107 1024 1107 := part (by decide +kernel)
theorem chunkH0 : Part fh tableh 1107 0 1107 := (combine (combine (combine okh0 okh128) (combine okh256 okh384)) (combine (combine okh512 okh640) (combine okh768 (combine okh896 okh1024))))
end Four
