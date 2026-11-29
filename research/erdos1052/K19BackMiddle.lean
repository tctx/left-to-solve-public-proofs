import K19BackMaps
import K19PackedMiddle8
import K19PackedMiddle11
import K19PackedMiddle13

namespace K19Middle
open JointListKernel Shape Eager

namespace Back8
def I : Input := {Packed8.I with above := K19BackMaps.aMap 2, clash := K19BackMaps.cMap 2}
def pass := Memo.checkCover I Packed8.keys Shape8.program Joint8.groups 0 (store (initial I))
end Back8

namespace Back11
def I : Input := {Packed11.I with above := K19BackMaps.aMap 8, clash := K19BackMaps.cMap 8}
def pass := Memo.checkCover I Packed11.keys Shape11.program Joint11.groups 0 (store (initial I))
end Back11

namespace Back13
def I : Input := {Packed13.I with above := K19BackMaps.aMap 26, clash := K19BackMaps.cMap 26}
def pass := Memo.checkCover I Packed13.keys Shape13.program Joint13.groups 0 (store (initial I))
end Back13
end K19Middle
