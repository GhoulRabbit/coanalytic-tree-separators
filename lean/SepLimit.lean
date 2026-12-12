import SepRecords

/-!
# Closedness under simultaneous approximation

If every finite box of the trees and every finite prefix of the
certificate can be realized together, their limit is a certificate.
Only finitely many entries are needed for each individual check.
-/
namespace TreeSep

def Limit (A B : Tree) (f : Real) :=
  ∀ n, ∃ A' B' g, View A' A n ∧ View B' B n ∧ Same g f n ∧ Cert A' B' g

theorem close_least (A : Tree) (f : Real) (x : Node) (a : ℕ) (k : ℕ → ℕ)
    (obs : ∀ n, ∃ T g, View T A n ∧ Same g f n ∧
      Least (fun i => T (next x i) ∧ g (k i) = 0) (g a)) :
    Least (fun i => A (next x i) ∧ f (k i) = 0) (f a) := by
  have one (i : ℕ) :
      ((A (next x i) ∧ f (k i) = 0) → 0 < f a ∧ f a ≤ i+1) ∧
      (f a = i+1 → A (next x i) ∧ f (k i) = 0) := by
    obtain ⟨b,hb⟩ := small_at (next x i)
    let n := max b (max (a+1) (k i+1))
    obtain ⟨T,g,v,e,l⟩ := obs n
    rw [← v _ (hb.up (by unfold n; omega)),← e a (by unfold n; omega),
      ← e (k i) (by unfold n; omega)]
    exact ⟨l.1 i,l.2 i⟩
  exact ⟨fun i => (one i).1,fun i => (one i).2⟩

theorem lane_same (i n : ℕ) {f g : Real}
    (e : Same g f ((Finset.range n).sup (cell i)+1)) :
    pre (lane g i) n = pre (lane f i) n :=
  same_iff.mp fun j hj => e (cell i j)
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hj)))

theorem close_cert {A B : Tree} {f : Real} (h : Limit A B f) : Cert A B f := by
  refine ⟨⟨fun x y => ?_,fun x y => ?_⟩,?_,fun i => ⟨?_,?_⟩⟩
  · apply close_least A f x (L x y) (fun i => R (next x i) y)
    intro n
    obtain ⟨T,_,g,v,_,e,z⟩ := h n
    exact ⟨T,g,v,e,z.1.1 x y⟩
  · apply close_least B f y (R x y) (fun j => L x (next y j))
    intro n
    obtain ⟨_,T,g,_,v,e,z⟩ := h n
    exact ⟨T,g,v,e,z.1.2 x y⟩
  · obtain ⟨_,_,g,_,_,e,z⟩ := h (R [] []+1)
    exact (e _ (Nat.lt_succ_self _)).symm.trans z.2.1
  · intro off j
    obtain ⟨_,_,g,_,_,e,z⟩ := h (max (tag i) (cell i j)+1)
    exact (e (cell i j) (by omega)).symm.trans
      ((z.2.2 i).1 ((e (tag i) (by omega)).trans off) j)
  intro on n
  obtain ⟨b,hb⟩ := small_at (pre (lane f i) n)
  let k := max b (max (tag i+1) ((Finset.range n).sup (cell i)+1))
  obtain ⟨_,T,g,_,v,e,z⟩ := h k
  have active : g (tag i) ≠ 0 := fun eq => on ((e _ (by unfold k; omega)).symm.trans eq)
  have step := (z.2.2 i).2 active n
  rw [lane_same i n (e.cut (by unfold k; omega))] at step
  exact (v _ (hb.up (by unfold k; omega))).mp step

end TreeSep

#print axioms TreeSep.close_least
#print axioms TreeSep.lane_same
#print axioms TreeSep.close_cert
