import SepPrescribe

/-!
# Hardness and the common homeomorphism class

The conclusions concern the standard coding by all downward closed
trees, where membership of a finite node need not be witnessed by a path.
No definability is needed for the two-sided hardness alternative.
-/
namespace TreeSep
noncomputable section

def Saturated (C : Tree → Prop) :=
  ∀ K T, Down K → Down T → SameSpace K T → (C K ↔ C T)

def Hard (C : Tree → Prop) :=
  ∀ A : Real → Prop, Coanalytic A → ∃ F, Embeds F ∧ ∀ z, A z ↔ C (F z)

def full : Tree := fun _ => True
theorem full_down : Down full := fun _ _ _ => trivial
theorem full_copy : BaireCopy full :=
  ⟨fun a => a,fun _ _ e => e,fun g => ⟨fun _ => ⟨g,rfl⟩,fun _ _ => trivial⟩,
    fun _ _ _ h => h,fun _ n => ⟨n,fun _ h => h⟩⟩

theorem two_spaces (K : Tree) {A : Real → Prop} (a : Coanalytic A) :
    ∃ F, Embeds F ∧ ∀ z, (A z → SameSpace K (F z)) ∧
      (¬A z → BaireCopy (F z)) := by
  obtain ⟨P,p,e⟩ := a
  exact prescribe (S := fun z _ => A z) K ⟨fun z _ => P z,p,fun z _ _ => e z⟩

theorem hardness {C : Tree → Prop} (inv : Saturated C)
    {K : Tree} (k : Down K) (yes : C K) (no : ¬C full) : Hard C := by
  intro A a
  obtain ⟨F,emb,h⟩ := two_spaces K a
  refine ⟨F,emb,fun z => ⟨?_,?_⟩⟩
  · intro u
    exact (inv K _ k (emb.2.1 z) ((h z).1 u)).mp yes
  · intro c
    by_contra u
    exact no ((inv full _ full_down (emb.2.1 z) (full_copy.same ((h z).2 u))).mpr c)

theorem dichotomy {C : Tree → Prop} (inv : Saturated C)
    (pos : ∃ K, Down K ∧ C K) (neg : ∃ T, Down T ∧ ¬C T) :
    (¬C full ∧ Hard C) ∨ (C full ∧ Hard (fun T => ¬C T)) := by
  by_cases h : C full
  · obtain ⟨T,t,n⟩ := neg
    have inv' : Saturated (fun T => ¬C T) :=
      fun K U k u iso => not_congr (inv K U k u iso)
    exact Or.inr ⟨h,hardness inv' t n (fun x => x h)⟩
  · obtain ⟨K,k,c⟩ := pos
    exact Or.inl ⟨h,hardness inv k c h⟩

theorem avoid (K : Tree) {S : Real → Tree → Prop} (s : Test S) :
    ∃ F, Embeds F ∧ ∀ z, (∀ T, Down T → SameSpace K T → ¬S z T) →
      ¬S z (F z) ∧ BaireCopy (F z) := by
  obtain ⟨F,e,h⟩ := prescribe K s
  refine ⟨F,e,fun z guard => ?_⟩
  have n : ¬S z (F z) := fun u => guard _ (e.2.1 z) ((h z).1 u) u
  exact ⟨n,(h z).2 n⟩

theorem misses_baire {C : Tree → Prop} (inv : Saturated C) (c : CoanalyticTrees C)
    {K : Tree} (k : Down K) (n : ¬C K) :
    ∀ T, Down T → BaireCopy T → ¬C T := by
  obtain ⟨F,e,h⟩ := avoid K c
  let z : Real := fun _ => 0
  obtain ⟨bad,b⟩ := h z (fun T t iso u => n ((inv K T k t iso).mpr u))
  exact fun T t p u => bad ((inv _ _ (e.2.1 z) t (b.same p)).mpr u)

theorem invariant_complete {C : Tree → Prop} (inv : Saturated C)
    (c : CoanalyticTrees C) (pos : ∃ K, Down K ∧ C K) (neg : ∃ T, Down T ∧ ¬C T) :
    Hard C := by
  obtain ⟨K,k,y⟩ := pos
  obtain ⟨T,t,n⟩ := neg
  exact hardness inv k y (misses_baire inv c t n full full_down full_copy)

end
end TreeSep

#print axioms TreeSep.full_down
#print axioms TreeSep.full_copy
#print axioms TreeSep.two_spaces
#print axioms TreeSep.hardness
#print axioms TreeSep.dichotomy
#print axioms TreeSep.avoid
#print axioms TreeSep.misses_baire
#print axioms TreeSep.invariant_complete
