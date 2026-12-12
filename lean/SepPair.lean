import SepClassical

/-!
# Separating a disjoint pair by the exact shape of the fibre

With a constant-in-T opponent the same closed relation codes the
empty set, a singleton, or a rich closed set, according to membership
in two disjoint coanalytic sets or their common exterior.
-/
namespace TreeSep
noncomputable section

theorem rich_no_unique {T : Tree} (r : Rich (Path T)) : ¬UB T := by
  rintro ⟨f,p,only⟩
  obtain ⟨i,h⟩ := r f p 0
  obtain ⟨g,q,_,large⟩ := h (f i)
  rw [only g q] at large
  omega

theorem Data.live_rich (D : Data) {z : Real} (h : ¬WF (D.opponent z)) :
    Rich (Path (D.result z)) := by
  obtain ⟨c,k⟩ := Classical.byContradiction (p := ∃ c, Path (D.opponent z) c) h
  intro f p n
  obtain ⟨e,l⟩ := D.from_output p
  obtain ⟨i,b⟩ := branch_rich _ k _ l n
  refine ⟨i+1,fun m => ?_⟩
  obtain ⟨g,q,s,t⟩ := b m
  refine ⟨cons 0 g,(D.to_path z g).mpr q,?_,t⟩
  have same : Same (cons 0 g) (cons 0 (tail f)) (n+1) := by
    rw [same_iff,pre_cons,pre_cons,same_iff.mp s]
  rw [← e] at same
  exact same.cut (Nat.le_succ _)

theorem Data.trichotomy (D : Data) {z : Real}
    (sep : WF (D.A z) → ¬WF (D.opponent z)) :
    (WF (D.A z) ↔ WF (D.result z)) ∧
    (WF (D.opponent z) ↔ UB (D.result z)) ∧
    (¬WF (D.opponent z) → Rich (Path (D.result z))) := by
  have nf (h : WF (D.result z)) : WF (D.A z) :=
    fun ⟨_,p⟩ => h (D.source_of_path z p)
  refine ⟨⟨?_,nf⟩,⟨?_,?_⟩,D.live_rich⟩
  · rintro wa ⟨_,p⟩
    obtain ⟨_,b⟩ := Classical.byContradiction (p := ∃ c, Path (D.opponent z) c) (sep wa)
    exact wa ((D.from_output p).2.pull (D.left z) b)
  · intro wb
    have live : ∃ f, Path (D.result z) f :=
      Classical.byContradiction fun w => sep (nf w) wb
    obtain ⟨f,p⟩ := live
    exact ⟨f,p,fun _ q => D.at_most_one wb q p⟩
  · exact fun u => Classical.byContradiction fun h => rich_no_unique (D.live_rich h) u

theorem complete_pair {X Y : Real → Prop} (a : Coanalytic X) (b : Coanalytic Y) :
    ∃ F, Embeds F ∧ ∀ z, (X z → ¬Y z) →
      (X z ↔ WF (F z)) ∧ (Y z ↔ UB (F z)) ∧ (¬Y z → Rich (Path (F z))) := by
  obtain ⟨p,cp,px⟩ := a
  obtain ⟨q,cq,qy⟩ := b
  let D := data p (fun z _ => q z)
  refine ⟨D.result,D.embeds,fun z disj => ?_⟩
  have x : X z ↔ WF (D.A z) :=
    (px z).trans (realized cp z (fun _ => False)).symm
  have y : Y z ↔ WF (D.opponent z) :=
    (qy z).trans (realized cq z (D.result z)).symm
  obtain ⟨l,r,h⟩ := D.trichotomy (z := z) (fun u v => disj (x.mpr u) (y.mpr v))
  exact ⟨x.trans l,y.trans r,fun ny => h fun e => ny (y.mpr e)⟩

end
end TreeSep

#print axioms TreeSep.rich_no_unique
#print axioms TreeSep.Data.live_rich
#print axioms TreeSep.Data.trichotomy
#print axioms TreeSep.complete_pair
