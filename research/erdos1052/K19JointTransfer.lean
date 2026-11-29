import K19JointRequests

/-! Connect the two compact lookup maps to closure and unique ownership on
ordinary prime supports. The graph validity requirements are shared by all
queries and do not depend on the numeric windows. -/
namespace K19JointTransfer
open K19ComputedMasks K19ForwardMasks K19JointRequests JointListKernel

def name (i : Nat) := K19PoolDecoder.forest.values[i]!

theorem triv (q : Requests) : q.valid (fun _ _=>True) := by
  induction q with
  | nil => trivial
  | node l k i r il ir => exact ⟨il,True.intro,ir⟩

theorem pool_value {p : Label} (pIn : p∈labels)
    (numbers : ∀r∈rows,name r.index=r.value) : name p.index=p.value := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp pIn
  exact numbers r hr

theorem ancestor {X : Nat → Prop} {v : Nat} {p : Label} (pIn : p∈labels)
    (numbers : ∀r∈rows,name r.index=r.value)
    (closed : ∀r∈rows,X r.value → ∀c∈r.kids,X (name c))
    (marked : (aboveMap.get v).testBit p.index=true) (hp : X p.value) : X v := by
  obtain ⟨i,_,bit⟩ := Requests.hit (triv aboveRequests) marked
  exact above_sound name X v numbers closed bit (pool_value pIn numbers ▸ hp)

def coherent (v i : Nat) := i<graph.size ∧ graph[i]!.value=v
def coherentCheck : Requests → Bool
  | .nil => true
  | .node l k i r => coherentCheck l && decide (i<graph.size ∧ graph[i]!.value=k) && coherentCheck r

theorem coherent_ok {q : Requests} (passed : coherentCheck q=true) : q.valid coherent := by
  induction q with
  | nil => trivial
  | node l k i r il ir =>
    simp only [coherentCheck,Bool.and_eq_true,decide_eq_true_eq] at passed
    exact ⟨il passed.1.1,passed.1.2,ir passed.2⟩

private theorem array_mem {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i<a.size) :
    a[i]!∈a.toList := by
  rw [getElem!_pos a i h]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

theorem conflicting {X Y : Nat → Prop} {v : Nat} {p : Label} (pIn : p∈labels)
    (numbers : ∀r∈rows,name r.index=r.value)
    (ok : clashRequests.valid coherent)
    (closed : ∀r∈rows,Y r.value → ∀c∈r.kids,Y (name c))
    (unique : ∀r∈rows,∀t∈rows,Y r.value → X t.value → ∀c∈r.kids,c∈t.kids → r.value=t.value)
    (marked : (clashMap.get v).testBit p.index=true) (hv : X v) : ¬Y p.value := by
  obtain ⟨i,⟨inside,valid⟩,bit⟩ := Requests.hit ok marked
  have mem : graph[i]!∈rows := array_mem graph i inside
  intro hp
  exact clash_sound name Y _ _ numbers closed
    (fun r hr yr c hc hct=>unique r hr _ mem yr (valid ▸ hv) c hc hct)
    bit (pool_value pIn numbers ▸ hp)

#print axioms ancestor
#print axioms conflicting
end K19JointTransfer
