import K19ComputedMasks

/-! Decode the first chunks independently and relate their rows to the
complete inventory. An upper-cutoff replay only needs a few chunks. -/
namespace K19PrefixInventory
open K19PoolDecoder K19ComputedMasks K19ForwardMasks

def Extends {α : Type} (a b : Array α) := ∃tail : Array α,b=a++tail

private theorem refl (a : Array α) : Extends a a := ⟨#[],by simp⟩

private theorem trans {a b c : Array α} (h : Extends a b) (k : Extends b c) : Extends a c := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := k
  exact ⟨t++u,Array.append_assoc⟩

private theorem push (a : Array α) (p : α) : Extends a (a.push p) := ⟨#[p],by simp⟩

private theorem value_size (k s : Nat) (f : Forest) : (chunk k s f).values.size=f.values.size+k := by
  induction k generalizing s f with
  | zero => simp [chunk]
  | succ k ih => simp only [chunk,ih,Array.size_push]; omega

private theorem value_extends (k s : Nat) (f : Forest) : Extends f.values (chunk k s f).values := by
  induction k generalizing s f with
  | zero => exact refl _
  | succ k ih => exact trans (push _ _) (ih _ _)

def fill (ls : List (Nat×Nat)) (f : Forest) := ls.foldl (fun a z=>chunk z.1 z.2 a) f
def count (ls : List (Nat×Nat)) := (ls.map Prod.fst).sum

private theorem fill_size (ls : List (Nat×Nat)) (f : Forest) : (fill ls f).values.size=f.values.size+count ls := by
  induction ls generalizing f with
  | nil => simp [fill,count]
  | cons z t ih =>
    change (fill t (chunk z.1 z.2 f)).values.size=_
    simp only [ih,value_size,count,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem fill_extends (ls : List (Nat×Nat)) (f : Forest) : Extends f.values (fill ls f).values := by
  induction ls generalizing f with
  | nil => exact refl _
  | cons z t ih => exact trans (value_extends _ _ _) (ih _)

private theorem agree {a b : Array Nat} (h : Extends a b) {i : Nat} (hi : i<a.size) : a[i]! = b[i]! := by
  obtain ⟨t,rfl⟩ := h
  have hb : i<(a++t).size := by simp; omega
  rw [getElem!_pos a i hi,getElem!_pos _ i hb,Array.getElem_append_left hi]

private theorem row_size (v : Array Nat) (k s : Nat) (rs : Array Row) :
    (rowChunk v k s rs).size=rs.size+k := by
  induction k generalizing s rs with
  | zero => simp [rowChunk]
  | succ k ih => simp only [rowChunk,ih,Array.size_push]; omega

private theorem row_agree {a b : Array Nat} (h : Extends a b) (k s : Nat) (rs : Array Row)
    (cap : rs.size+k≤a.size) : rowChunk a k s rs=rowChunk b k s rs := by
  induction k generalizing s rs with
  | zero => rfl
  | succ k ih =>
    simp only [rowChunk]
    rw [agree h (by omega : rs.size<a.size)]
    apply ih
    simp only [Array.size_push]
    omega

private theorem row_extends (v : Array Nat) (k s : Nat) (rs : Array Row) : Extends rs (rowChunk v k s rs) := by
  induction k generalizing s rs with
  | zero => exact refl _
  | succ k ih => exact trans (push _ _) (ih _ _)

def assemble (v : Array Nat) (ls : List (Nat×Nat)) (rs : Array Row) :=
  ls.foldl (fun a z=>rowChunk v z.1 z.2 a) rs

private theorem assemble_extends (v : Array Nat) (ls : List (Nat×Nat)) (rs : Array Row) :
    Extends rs (assemble v ls rs) := by
  induction ls generalizing rs with
  | nil => exact refl _
  | cons z t ih => exact trans (row_extends _ _ _ _) (ih _)

private theorem assemble_agree {a b : Array Nat} (h : Extends a b) (ls : List (Nat×Nat)) (rs : Array Row)
    (cap : rs.size+count ls≤a.size) : assemble a ls rs=assemble b ls rs := by
  induction ls generalizing rs with
  | nil => rfl
  | cons z t ih =>
    change assemble a t (rowChunk a z.1 z.2 rs)=assemble b t (rowChunk b z.1 z.2 rs)
    simp only [count,List.map_cons,List.sum_cons] at cap
    rw [row_agree h _ _ _ (by omega)]
    apply ih
    rw [row_size]
    unfold count
    omega

def localRows (parts : Nat) :=
  let cs := chunks.take parts
  assemble (decode cs).values cs #[]

theorem local_extends (parts : Nat) : Extends (localRows parts) graph := by
  let cs := chunks.take parts
  let rest := chunks.drop parts
  have split : cs++rest=chunks := List.take_append_drop parts chunks
  have h : Extends (decode cs).values forest.values := by
    unfold forest
    rw [←split]
    exact fill_extends rest (decode cs) |>.elim fun t eq=>⟨t,by simpa only [decode,fill,List.foldl_append] using eq⟩
  have size : (decode cs).values.size=count cs := by simpa only [fill,decode,Array.size_empty,Nat.zero_add] using fill_size cs ⟨#[],#[]⟩
  change Extends (assemble (decode cs).values cs #[]) (assemble forest.values chunks #[])
  rw [assemble_agree h cs #[] (by simp [size]),←split]
  simpa only [assemble,List.foldl_append] using assemble_extends forest.values rest (assemble forest.values cs #[])

#print axioms local_extends
end K19PrefixInventory
