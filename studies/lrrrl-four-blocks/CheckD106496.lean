import TableD
namespace Four
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okd106496 : Part fd tabled 106751 106496 106624 := part (by decide +kernel)
theorem okd106624 : Part fd tabled 106751 106624 106751 := part (by decide +kernel)
theorem chunkD106496 : Part fd tabled 106751 106496 106751 := (combine okd106496 okd106624)
end Four
