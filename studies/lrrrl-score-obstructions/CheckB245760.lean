import TableB
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okb245760 : Part fb tableb 247187 245760 245888 := part (by decide +kernel)
theorem okb245888 : Part fb tableb 247187 245888 246016 := part (by decide +kernel)
theorem okb246016 : Part fb tableb 247187 246016 246144 := part (by decide +kernel)
theorem okb246144 : Part fb tableb 247187 246144 246272 := part (by decide +kernel)
theorem okb246272 : Part fb tableb 247187 246272 246400 := part (by decide +kernel)
theorem okb246400 : Part fb tableb 247187 246400 246528 := part (by decide +kernel)
theorem okb246528 : Part fb tableb 247187 246528 246656 := part (by decide +kernel)
theorem okb246656 : Part fb tableb 247187 246656 246784 := part (by decide +kernel)
theorem okb246784 : Part fb tableb 247187 246784 246912 := part (by decide +kernel)
theorem okb246912 : Part fb tableb 247187 246912 247040 := part (by decide +kernel)
theorem okb247040 : Part fb tableb 247187 247040 247168 := part (by decide +kernel)
theorem okb247168 : Part fb tableb 247187 247168 247187 := part (by decide +kernel)
theorem chunkB245760 : Part fb tableb 247187 245760 247187 := (combine (combine (combine okb245760 (combine okb245888 okb246016)) (combine okb246144 (combine okb246272 okb246400))) (combine (combine okb246528 (combine okb246656 okb246784)) (combine okb246912 (combine okb247040 okb247168))))
end Five
