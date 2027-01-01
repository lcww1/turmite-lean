import TableD
namespace Six
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okd139264 : Part fd tabled 140894 139264 139392 := part (by decide +kernel)
theorem okd139392 : Part fd tabled 140894 139392 139520 := part (by decide +kernel)
theorem okd139520 : Part fd tabled 140894 139520 139648 := part (by decide +kernel)
theorem okd139648 : Part fd tabled 140894 139648 139776 := part (by decide +kernel)
theorem okd139776 : Part fd tabled 140894 139776 139904 := part (by decide +kernel)
theorem okd139904 : Part fd tabled 140894 139904 140032 := part (by decide +kernel)
theorem okd140032 : Part fd tabled 140894 140032 140160 := part (by decide +kernel)
theorem okd140160 : Part fd tabled 140894 140160 140288 := part (by decide +kernel)
theorem okd140288 : Part fd tabled 140894 140288 140416 := part (by decide +kernel)
theorem okd140416 : Part fd tabled 140894 140416 140544 := part (by decide +kernel)
theorem okd140544 : Part fd tabled 140894 140544 140672 := part (by decide +kernel)
theorem okd140672 : Part fd tabled 140894 140672 140800 := part (by decide +kernel)
theorem okd140800 : Part fd tabled 140894 140800 140894 := part (by decide +kernel)
theorem chunkD139264 : Part fd tabled 140894 139264 140894 := (combine (combine (combine okd139264 (combine okd139392 okd139520)) (combine okd139648 (combine okd139776 okd139904))) (combine (combine okd140032 (combine okd140160 okd140288)) (combine (combine okd140416 okd140544) (combine okd140672 okd140800))))
end Six
