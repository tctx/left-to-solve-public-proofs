import K19Partial11Indices
import K19FilteredThirteen

/-! Explicit charge indices removed by the second physical cutoff. -/
namespace K19MiddleCombined
open K19Middle
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def checkPair (pair : Nat × Nat) : Bool :=
  KeyTree.key pair.1 == pair.2 && Frozen13RangeFilter.selected.has pair.2

theorem projection {L : List (Nat × Nat)} (c : L.all checkPair = true) :
    (L.map Prod.fst).all (fun d=>Frozen13RangeFilter.selected.has (KeyTree.key d))=true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hd
  have eq := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c p h)
  rw [beq_iff_eq.mp eq.1]
  exact eq.2

def pair0 : List (Nat × Nat) := [(3031, 290999218408692), (32900, 290930620868064), (52049, 474092202107499), (52413, 489905527831380), (53302, 489981678158246), (57205, 474149924872743), (86771, 290948694683221), (106533, 323352091716065), (120223, 323369678419848), (120863, 490038768977462), (128188, 562837610270335), (173481, 474176897547740), (180806, 544619341890163), (186851, 544770316921616)]
def extra0 := pair0.map Prod.fst
theorem checked0 : extra0.all (fun d=>Frozen13RangeFilter.selected.has (KeyTree.key d))=true :=
  projection (L:=pair0) (by decide +kernel)
#print axioms checked0
def pair1 : List (Nat × Nat) := [(215831, 544557252337502), (216195, 562720936887121), (221876, 544708210156985), (222240, 562876929898407), (222809, 323370486047524), (243228, 290967496321417), (278236, 544554400256006), (305091, 562691738224495), (311092, 474124022954238), (312345, 490014565499182), (326604, 281526667784524), (337263, 544654536190765), (347050, 562871033854730), (388440, 490038650202774)]
def extra1 := pair1.map Prod.fst
theorem checked1 : extra1.all (fun d=>Frozen13RangeFilter.selected.has (KeyTree.key d))=true :=
  projection (L:=pair1) (by decide +kernel)
#print axioms checked1
def pair2 : List (Nat × Nat) := [(392023, 544773038092856), (403063, 290931276962599), (405713, 544802667596717), (409091, 544699651585429), (409775, 489956135061266), (414042, 489939633700357), (416753, 290947100340026), (454428, 544770184881197), (471540, 323313456121900), (474349, 562671245510433), (503507, 562907407613138), (510788, 544616357480342), (516833, 544767331684481), (518086, 281512762916133)]
def extra2 := pair2.map Prod.fst
theorem checked2 : extra2.all (fun d=>Frozen13RangeFilter.selected.has (KeyTree.key d))=true :=
  projection (L:=pair2) (by decide +kernel)
#print axioms checked2
def extraIndices := extra0 ++ (extra1 ++ extra2)

theorem extra_hit {d : Nat} (h : d∈extraIndices) : Frozen13RangeFilter.selected.has (KeyTree.key d)=true := by
  have ok : extraIndices.all (fun v=>Frozen13RangeFilter.selected.has (KeyTree.key v))=true := by
    simp only [extraIndices,List.all_append,checked0,checked1,checked2,Bool.and_self]
  exact List.all_eq_true.mp ok d h

def retained := Frozen11RangeFilter.keptIndices.filter (fun d=> !extraIndices.contains d)
theorem total_retained : retained.length=681 := by decide +kernel
def fine : List Nat := [65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130]
def bulkIndices := retained.filter (fun d=> !fine.contains d)
theorem bulk_count : bulkIndices.length=660 := by decide +kernel
#print axioms bulk_count
#print axioms extra_hit
#print axioms total_retained
end K19MiddleCombined
