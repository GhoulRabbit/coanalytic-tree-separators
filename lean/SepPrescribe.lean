import SepProducts

/-!
# Prescribing an arbitrary branch space with a Baire alternative

Even the demand can inspect the output. On success of the demand
the branch space is homeomorphic to the prescribed closed space.
On failure it is homeomorphic to the full Baire space.
-/
namespace TreeSep
noncomputable section

theorem feedback_embeds (P : Fibre) : Embeds (feedback P) :=
  ⟨embedding P,feedback_down P,fun _ _ _ h => continuous P h,recover P⟩

def free : Fibre := fun _ _ _ => True
theorem free_closed : Closed free := fun _ _ _ _ => trivial

def always (P : Fibre) := data (fun _ _ => True) P

theorem always_live (P : Fibre) (z : Real) : ∃ a, Path ((always P).A z) a :=
  ⟨_,(Layer.path free_closed z (fun _ => False) (fun _ => 0)).mpr trivial⟩

theorem always_exists (P : Fibre) (z : Real) (T : Tree) :
    ∃ f, (always P).check z T f := by
  obtain ⟨a,h⟩ := always_live P z
  exact ⟨_,from_path h _⟩

theorem always_unique {P : Fibre} (p : Closed P) (z : Real) (T : Tree)
    (w : ¬∃ f, P z T f) : ∃! f, (always P).check z T f := by
  obtain ⟨g,h⟩ := always_exists P z T
  exact ⟨g,h,fun _ q => Cert.unique ((always P).left z) ((always P).right z T)
    ((realized p z T).mpr w) q h⟩

theorem always_rich {P : Fibre} (p : Closed P) (z : Real) (T : Tree)
    (w : ∃ f, P z T f) : Rich ((always P).check z T) := by
  obtain ⟨f,h⟩ := w
  exact branch_rich _ ((Layer.path p z T f).mpr h)

theorem prescribe (K : Tree) {S : Real → Tree → Prop} (s : Test S) :
    ∃ F, Embeds F ∧ ∀ z, (S z (F z) → SameSpace K (F z)) ∧
      (¬S z (F z) → BaireCopy (F z)) := by
  obtain ⟨P,p,e⟩ := s
  by_cases k : WF K
  · let U := times P free
    refine ⟨feedback U,feedback_embeds U,fun z => ⟨?_,?_⟩⟩
    · intro h
      apply k.same
      rintro ⟨f,t⟩
      obtain ⟨_,q⟩ := decode_path (p.times free_closed) t
      exact (e z _ (feedback_down U z)).mp h ⟨_,q.1⟩
    · intro h
      have w : ∃ f, P z (feedback U z) f :=
        Classical.byContradiction fun v => h ((e z _ (feedback_down U z)).mpr v)
      exact feedback_copy p free_closed z w ⟨fun _ => 0,trivial⟩ free_rich
  · let U := place K (always P).check
    refine ⟨feedback U,feedback_embeds U,fun z => ⟨?_,?_⟩⟩
    · intro h
      exact feedback_shape K (always P).closed z
        (always_unique p z _ ((e z _ (feedback_down U z)).mp h))
    · intro h
      have w : ∃ f, P z (feedback U z) f :=
        Classical.byContradiction fun v => h ((e z _ (feedback_down U z)).mpr v)
      exact feedback_copy (closed_paths K) (always P).closed z
        (Classical.byContradiction k) (always_exists P z _) (always_rich p z _ w)

end
end TreeSep

#print axioms TreeSep.feedback_embeds
#print axioms TreeSep.free_closed
#print axioms TreeSep.always_live
#print axioms TreeSep.always_exists
#print axioms TreeSep.always_unique
#print axioms TreeSep.always_rich
#print axioms TreeSep.prescribe
