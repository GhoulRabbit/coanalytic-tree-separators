import SepNested
import SepPair
import SepMain

/-!
# Every nonempty rich branch space is a copy of Baire space

The forward modulus and a pointwise inverse modulus are given with
prefix neighbourhoods. The range is the entire set of infinite paths.
-/
namespace TreeSep
noncomputable section

def BaireCopy (T : Tree) :=
  ∃ F : Real → Real, Function.Injective F ∧ (∀ g, Path T g ↔ ∃ f, F f = g) ∧
    (∀ f g n, Same f g n → Same (F f) (F g) n) ∧
    ∀ f n, ∃ m, ∀ g, Same (F g) (F f) m → Same g f n

namespace Cut
variable {T : Tree} (r : Rich (Path T)) (c : Cut T)

theorem covers {g : Real} (p : Path T g) (h : c.Holds g) :
    ∃ f, point r c f = g := by
  let V := {d : Cut T // d.Holds g}
  have nextPiece (d : V) : ∃ i, ((scheme r d.val).child i).Holds g :=
    (scheme r d.val).cover _ p d.property
  choose num ok using nextPiece
  let go : V → V := fun d => ⟨(scheme r d.val).child (num d),ok d⟩
  let route : ℕ → V := Nat.rec ⟨c,h⟩ (fun _ d => go d)
  let f : Real := fun n => num (route n)
  have e (n : ℕ) : chain r c f n = (route n).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [chain,ih]
  refine ⟨f,?_⟩
  funext i
  unfold point
  rw [e]
  have hi := lt_of_lt_of_le i.lt_succ_self (high r c f (i+1))
  rw [e (i+1)] at hi
  exact ((route (i+1)).property i hi).symm

theorem injective : Function.Injective (point r c) := by
  intro f g h
  funext i
  apply distinct r c (f := f) (g := g) (i+1) _ i i.lt_succ_self
  rw [← h]
  exact stays r c f (i+1)

end Cut

theorem Rich.homeomorphism {T : Tree} (r : Rich (Path T)) (ne : ¬WF T) :
    BaireCopy T := by
  obtain ⟨g,p⟩ := Classical.byContradiction (p := ∃ g, Path T g) ne
  let c : Cut T := ⟨g,p,0⟩
  refine ⟨Cut.point r c,Cut.injective r c,fun f => ⟨?_,?_⟩,
    fun _ _ _ h => Cut.together r c h,Cut.inverse_near r c⟩
  · exact fun t => Cut.covers r c t fun i h => False.elim (Nat.not_lt_zero i h)
  · rintro ⟨a,rfl⟩
    exact Cut.follows r c a

theorem exact_fibres (D : ℕ → Data) :
    ∃ F, Embeds F ∧ ∀ z, (∀ i, (D i).Valid z) →
      ((∀ j, WF ((D j).A z)) ↔ WF (F z)) ∧
      (∀ i, WF (F z) ↔ WF ((D i).B z (F z))) ∧
      (WF (F z) → ∀ j, Boost ((D j).A z) (F z) ∧
        ∀ i, Boost ((D j).A z) ((D i).B z (F z))) ∧
      (¬WF (F z) → BaireCopy (F z)) := by
  obtain ⟨F,e,h⟩ := rank_amplification D
  refine ⟨F,e,fun z v => ?_⟩
  obtain ⟨a,b,k,r⟩ := h z v
  exact ⟨a,b,k,r.homeomorphism⟩

theorem separator_homeomorphism {C : Tree → Prop} (c : CoanalyticTrees C)
    (valid : Separates C) {A : Real → Prop} (a : Coanalytic A) :
    ∃ F, Embeds F ∧ ∀ z, (A z ↔ C (F z)) ∧
      (A z ↔ WF (F z)) ∧ (¬A z → BaireCopy (F z)) := by
  obtain ⟨F,e,h⟩ := goh c valid a
  refine ⟨F,e,fun z => ?_⟩
  obtain ⟨u,w,k⟩ := h z
  exact ⟨u,w,fun n => k.homeomorphism fun wf => n (w.mpr wf)⟩

end
end TreeSep

#print axioms TreeSep.Cut.covers
#print axioms TreeSep.Cut.injective
#print axioms TreeSep.Rich.homeomorphism
#print axioms TreeSep.exact_fibres
#print axioms TreeSep.separator_homeomorphism
