import SepBase

/-!
# Realizing closed fibres by a strictly delayed tree operator

The first child carries certificates. Each positive child records a
coordinate of the parameter in a terminal node. At depth n+1 the main
part of the tree can see at most n input coordinates and the n-box of
the tentative output, even if the defining predicate depends on both.
-/
namespace TreeSep

abbrev Fibre := Real → Tree → Real → Prop

def Closed (P : Fibre) :=
  ∀ z T f, (∀ n, ∃ w U g, Same w z n ∧ View U T n ∧ Same g f n ∧ P w U g) → P z T f

def Possible (P : Fibre) (z : Real) (T : Tree) (s : Node) :=
  ∃ w U f, Same w z s.length ∧ View U T s.length ∧ pre f s.length = s ∧ P w U f

def Layer (P : Fibre) (z : Real) (T : Tree) : Tree
  | [] => True
  | 0 :: s => Possible P z T s
  | (i+1) :: s => s = [] ∨ s = [z i]

variable {P : Fibre} {z w : Real} {T U : Tree} {x y : Node}

theorem Possible.down (h : Possible P z T (x ++ y)) : Possible P z T x := by
  obtain ⟨a,V,f,p,t,e,g⟩ := h
  have le : x.length ≤ (x ++ y).length := by simp
  refine ⟨a,V,f,p.cut le,t.cut le,?_,g⟩
  obtain ⟨l,hl⟩ := pre_prefix f le
  rw [e] at hl
  have cut := congrArg (List.take x.length) hl
  rw [List.take_left,List.take_append_of_le_length (by simp),List.take_of_length_le
    (by simp)] at cut
  exact cut.symm

theorem Layer.down (P : Fibre) (z : Real) (T : Tree) : Down (Layer P z T) := by
  intro x y h
  cases x with
  | nil => trivial
  | cons i x =>
    cases i with
    | zero => exact Possible.down (x:=x) (y:=y) h
    | succ i =>
      change x ++ y = [] ∨ x ++ y = [z i] at h
      change x = [] ∨ x = [z i]
      cases x with
      | nil => exact Or.inl rfl
      | cons j u =>
        simp at h
        simp [h]

theorem Possible.move {n : ℕ} (a : Same z w n) (b : View T U n) (le : x.length ≤ n)
    (h : Possible P z T x) : Possible P w U x := by
  obtain ⟨p,S,f,v,u,e,g⟩ := h
  exact ⟨p,S,f,v.trans (a.cut le),u.trans (b.cut le),e,g⟩

theorem Layer.delay (P : Fibre) {n : ℕ} (a : Same z w n) (b : View T U n) :
    View (Layer P z T) (Layer P w U) (n+1) := by
  intro s h
  cases s with
  | nil => exact Iff.rfl
  | cons i s =>
    cases i with
    | zero =>
      have lt := h.1
      rw [List.length_cons] at lt
      exact ⟨Possible.move a b (by omega),Possible.move a.symm b.symm (by omega)⟩
    | succ i =>
      have le := h.2 (i+1) (by simp)
      rw [Layer,Layer,a i (by omega)]

theorem Layer.path (closed : Closed P) (z : Real) (T : Tree) (f : Real) :
    Path (Layer P z T) (cons 0 f) ↔ P z T f := by
  constructor
  · intro h
    apply closed
    intro n
    have a := h (n+1)
    rw [pre_cons,Layer] at a
    obtain ⟨w,U,g,p,q,e,r⟩ := a
    rw [pre_length] at p q e
    exact ⟨w,U,g,p,q,same_iff.mpr e,r⟩
  intro g n
  cases n with
  | zero => trivial
  | succ n =>
    rw [pre_cons,Layer]
    exact ⟨z,T,f,Same.self _ _,View.self _ _,by rw [pre_length],g⟩

theorem Layer.first {f : Real} (h : Path (Layer P z T) f) : f 0 = 0 := by
  have t := h (2+1)
  rw [pre_head] at t
  cases e : f 0 with
  | zero => rfl
  | succ i =>
    rw [e,Layer] at t
    rcases t with u | u <;> have eq := congrArg List.length u <;> simp at eq

theorem restore (f : Real) : cons (f 0) (tail f) = f := by
  funext n
  cases n <;> rfl

theorem Layer.decode (closed : Closed P) {f : Real} (h : Path (Layer P z T) f) :
    f = cons 0 (tail f) ∧ P z T (tail f) := by
  have eq := restore f
  rw [Layer.first h] at eq
  exact ⟨eq.symm,(Layer.path closed _ _ _).mp (eq.symm ▸ h)⟩

end TreeSep

#print axioms TreeSep.Possible.down
#print axioms TreeSep.Layer.down
#print axioms TreeSep.Possible.move
#print axioms TreeSep.Layer.delay
#print axioms TreeSep.Layer.path
#print axioms TreeSep.Layer.first
#print axioms TreeSep.restore
#print axioms TreeSep.Layer.decode
