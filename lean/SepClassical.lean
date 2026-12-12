import SepDiagonal

/-!
# The classical separator theorem in closed-projection form

The coanalytic predicates are given by closed witness relations. Both
the test and the input may depend on an arbitrary Baire parameter.
The two validity inclusions are used only at the selected parameter.
-/
namespace TreeSep
noncomputable section

def Coanalytic (A : Real → Prop) :=
  ∃ P : Real → Real → Prop, Closed (fun z _ => P z) ∧
    ∀ z, A z ↔ ¬∃ f, P z f

def Test (S : Real → Tree → Prop) :=
  ∃ P : Fibre, Closed P ∧ ∀ z T, Down T → (S z T ↔ ¬∃ f, P z T f)

def Separates (S : Tree → Prop) :=
  ∀ T, Down T → (WF T → S T) ∧ (UB T → ¬S T)

def Embeds (F : Real → Tree) :=
  Function.Injective F ∧ (∀ z, Down (F z)) ∧
    (∀ z w n, Same z w n → View (F z) (F w) (n+1)) ∧
    ∀ z n, ∃ b, ∀ w, View (F w) (F z) b → Same w z n

theorem Data.embeds (D : Data) : Embeds D.result :=
  ⟨embedding D.check,D.output,fun _ _ _ h => continuous D.check h,recover D.check⟩

theorem realized {P : Fibre} (closed : Closed P) (z : Real) (T : Tree) :
    WF (Layer P z T) ↔ ¬∃ f, P z T f := by
  constructor
  · rintro h ⟨f,hf⟩
    exact h ⟨_,(Layer.path closed z T f).mpr hf⟩
  rintro h ⟨f,hf⟩
  exact h ⟨_,(Layer.decode closed hf).2⟩

def data (a : Real → Real → Prop) (b : Fibre) : Data where
  A := fun z => Layer (fun w _ => a w) z (fun _ => False)
  B := Layer b
  left := fun z => Layer.down _ z _
  right := Layer.down b
  first := fun _ n => ⟨n,fun _ e =>
    (Layer.delay _ e (View.self _ n)).cut (Nat.le_succ n)⟩
  second := fun _ _ n => ⟨n,fun _ _ e v =>
    (Layer.delay b e v).cut (Nat.le_succ n)⟩

theorem parametric {A : Real → Prop} {S : Real → Tree → Prop}
    (a : Coanalytic A) (b : Test S) :
    ∃ F, Embeds F ∧ ∀ z, Separates (S z) →
      (A z ↔ WF (F z)) ∧ (WF (F z) ↔ S z (F z)) ∧ Rich (Path (F z)) := by
  obtain ⟨p,cp,pa⟩ := a
  obtain ⟨q,cq,qb⟩ := b
  let D := data p q
  refine ⟨D.result,D.embeds,fun z valid => ?_⟩
  have source : A z ↔ WF (D.A z) :=
    (pa z).trans (realized cp z (fun _ => False)).symm
  have member (T : Tree) (h : Down T) : S z T ↔ WF (D.B z T) :=
    (qb z T h).trans (realized cq z T).symm
  have good : D.Valid z := by
    intro T h
    obtain ⟨l,r⟩ := valid T h
    exact ⟨fun e => (member _ h).mp (l e),fun u v => r u ((member _ h).mpr v)⟩
  exact ⟨source.trans (D.diagonal good),
    (D.accepted good).symm.trans (member _ (D.output z)).symm,D.rich good⟩

def CoanalyticTrees (C : Tree → Prop) := Test (fun _ => C)

theorem goh {C : Tree → Prop} (c : CoanalyticTrees C) (valid : Separates C)
    {A : Real → Prop} (a : Coanalytic A) :
    ∃ F, Embeds F ∧ ∀ z, (A z ↔ C (F z)) ∧
      (A z ↔ WF (F z)) ∧ Rich (Path (F z)) := by
  obtain ⟨F,embed,h⟩ := parametric a c
  exact ⟨F,embed,fun z => let r := h z valid
                          ⟨r.1.trans r.2.1,r.1,r.2.2⟩⟩

end
end TreeSep

#print axioms TreeSep.Data.embeds
#print axioms TreeSep.realized
#print axioms TreeSep.parametric
#print axioms TreeSep.goh
