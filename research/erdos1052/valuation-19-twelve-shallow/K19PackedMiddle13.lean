import K19JointMiddle13
import K19LocalMasks
import K19RangeWords
import K19MemoSearch
namespace K19Middle.Packed13
open JointListKernel Shape Eager Bits
private def words : List (Nat×Nat×Nat) := [(16,281512762916133,0x7acbbf5a3f6b8007696a2c6eb004685a8f6b40005f89efe9b003af996a8930002b8eceac700688ba2bb970040cebdf6fa003af7c9a4fb004bfaa4db8000028dbef7b3c5f1000afebdc1c10036b78cadcf0001a8c1d682870033e6ade8a70000),(16,323352091716065,0x6c2c7d3c300038dfbebc50063d9a6df8a000d84fbfde900038df78ce30043ffed95890040caf099fe0002b5defdb6eac80044c5c185cf0047c696e1fd0044e9eee3b70025b0a5c30079b799cb910003818dd79c0041c1ff9ba70000),(16,334172919312314,0x36e8def5000dd5b3acf70052808fddfc007781a4f9bf0005a2b5adbb00029292da89da0064bdc9b7b50060beffd2a90076c5aead93001fe5f5c3caf3a10053efd1e2e60043dbcc808300038e8286ff004a9ddaf89a003dbed2908e0000),(16,489905527831380,0xad0c1a7ac0001dc9fabd5c8001ff185e0a40001a888d994e80001838df9d1ba000b8f89f5dd0001dc97c3d0b8000acffd9ed8000cb2cec6d993d00038d1b7a00059dcbdd2e8007ac1f3ff88005f93f2f594003dbcbb928d007f86f985b10000),(10,544770316921616,0x71c4f48aab0015fbb9f99d007cc1cdd98b0003b2d29a96ae006ce380f7e2004cabd880ce00048885d1f4f6f4006eb0b9b2f5000a91c78ea80000)]
def keys := RangeWords.tree (RangeWords.unpack words) 7 0 74
def I : Input := {Joint13.I 0 with pool := K19LocalMasks.labelsAt 26 (10^13), above := K19LocalMasks.aMap 26, clash := K19LocalMasks.cMap 26}
def rootState (bs : List Bool) := (bs.zip Joint13.groups).foldl (fun x z=>store (clusterB I z.1 x.toBits z.2)) (store (initial I))
def pass := Memo.checkCover I keys Shape13.program Joint13.groups 0 (store (initial I))
end K19Middle.Packed13
