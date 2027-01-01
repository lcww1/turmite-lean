import TableD
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okd49152 : Part fd tabled 49548 49152 49280 := part (by decide +kernel)
theorem okd49280 : Part fd tabled 49548 49280 49408 := part (by decide +kernel)
theorem okd49408 : Part fd tabled 49548 49408 49536 := part (by decide +kernel)
theorem okd49536 : Part fd tabled 49548 49536 49548 := part (by decide +kernel)
theorem chunkD49152 : Part fd tabled 49548 49152 49548 := (combine (combine okd49152 okd49280) (combine okd49408 okd49536))
end Five
