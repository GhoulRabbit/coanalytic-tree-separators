import SepBase

/-!
# Comparing trees without choosing strategies

A relation R simulates B inside A when each extension on the B side
can be matched on the A side. The greatest such relation is a fixed
point. Every fixed point agrees with it when either tree is well founded.
-/
namespace TreeSep

def prepend : Node → Real → Real
  | [],f => f
  | i :: x,f => cons i (prepend x f)

theorem pre_append (x : Node) (f : Real) (n : ℕ) :
    pre (prepend x f) (x.length + n) = x ++ pre f n := by
  induction x with
  | nil => simp [prepend]
  | cons i x ih =>
    rw [prepend,List.length_cons,Nat.add_right_comm,pre_cons,ih,List.cons_append]

theorem descend {T : Tree} (down : Down T) (P : Node → Prop) {x : Node} (px : P x)
    (step : ∀ u, P u → ∃ i, T (next u i) ∧ P (next u i)) :
    ∃ f, Path T f := by
  choose go legal again using fun u : {u // P u} => step u u.property
  let seq : ℕ → {u // P u} := Nat.rec ⟨x,px⟩
    fun _ u => ⟨next u (go u),again u⟩
  let f := fun n => go (seq n)
  have eq (n : ℕ) : (seq n).val = x ++ pre f n := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change next (seq n).val (f n) = x ++ pre f (n+1)
      rw [ih,pre_succ,next,next,List.append_assoc]
  refine ⟨prepend x f,fun n => ?_⟩
  obtain ⟨y,hy⟩ := pre_prefix (prepend x f) (show n ≤ x.length+(n+1) by omega)
  have h : T (pre (prepend x f) (x.length+(n+1))) := by
    rw [pre_append,← eq]
    exact legal (seq n)
  rw [hy] at h
  exact down _ _ h

theorem WF.induct {T : Tree} (wf : WF T) (down : Down T) (P : Node → Prop)
    (step : ∀ u, (∀ i, T (next u i) → P (next u i)) → P u) : ∀ x, P x := by
  intro x
  by_contra miss
  apply wf
  apply descend down (fun y => ¬P y) miss
  intro u bad
  by_contra! h
  exact bad (step u (by simpa using h))

def Move (A : Tree) (R : Rel) (x y : Node) := ∃ i, A (next x i) ∧ R (next x i) y
def Round (A B : Tree) (R : Rel) (x y : Node) :=
  ∀ j, B (next y j) → Move A R x (next y j)
def Sim (A B : Tree) (R : Rel) := ∀ x y, R x y → Round A B R x y
def Fixed (A B : Tree) (R : Rel) := ∀ x y, R x y ↔ Round A B R x y
def Maximal (A B : Tree) : Rel := fun x y => ∃ R, Sim A B R ∧ R x y

def Strict (A B : Tree) :=
  ∃ j, B (next [] j) ∧ ∃ R, Sim B A R ∧ R (next [] j) []

variable {A B : Tree} {R U : Rel}

theorem Maximal.moves (A B : Tree) : Sim A B (Maximal A B) := by
  rintro x y ⟨R,sim,r⟩ j b
  obtain ⟨i,a,z⟩ := sim x y r j b
  exact ⟨i,a,R,sim,z⟩

theorem Maximal.fixed (A B : Tree) : Fixed A B (Maximal A B) := by
  intro x y
  refine ⟨Maximal.moves _ _ _ _,fun h => ⟨Round A B (Maximal A B),?_,h⟩⟩
  intro u v ready j b
  obtain ⟨i,a,z⟩ := ready j b
  exact ⟨i,a,Maximal.moves A B _ _ z⟩

theorem Maximal.live {x : Node} (h : Live A x) (B : Tree) (y : Node) :
    Maximal A B x y := by
  refine ⟨fun u _ => Live A u,?_,h⟩
  intro u _ live _ _
  exact live_step live

theorem Fixed.sim (h : Fixed A B R) : Sim A B R := fun x y => (h x y).mp

theorem Fixed.unique (a : Down A) (b : Down B) (wf : WF A ∨ WF B)
    (h : Fixed A B R) (q : Fixed A B U) : R = U := by
  have step (x y : Node)
      (ih : ∀ i, A (next x i) → ∀ j, B (next y j) →
        (R (next x i) (next y j) ↔ U (next x i) (next y j))) :
      R x y ↔ U x y := by
    rw [h x y,q x y]
    constructor
    · intro r j e
      obtain ⟨i,t,w⟩ := r j e
      exact ⟨i,t,(ih i t j e).mp w⟩
    intro r j e
    obtain ⟨i,t,w⟩ := r j e
    exact ⟨i,t,(ih i t j e).mpr w⟩
  funext x y
  apply propext
  rcases wf with l | r
  · exact l.induct a (fun u => ∀ v, R u v ↔ U u v)
      (fun u ih v => step u v (fun i e _ _ => ih i e _)) x y
  exact r.induct b (fun v => ∀ u, R u v ↔ U u v)
    (fun v ih u => step u v (fun _ _ j e => ih j e _)) y x

theorem Sim.transfer (a : Down A) (h : Sim A B R) {x y : Node}
    (r : R x y) (live : Live B y) : ∃ f, Path A f := by
  apply descend a (fun u => ∃ v, R u v ∧ Live B v) (x:=x) ⟨y,r,live⟩
  rintro u ⟨v,hv,active⟩
  obtain ⟨j,b,s⟩ := live_step active
  obtain ⟨i,t,k⟩ := h _ _ hv j b
  exact ⟨i,t,next v j,k,s⟩

/-- The dual position is the negation of the existential half move. -/
theorem Fixed.strict (h : Fixed A B R) (miss : ¬R [] []) : Strict A B := by
  let L : Rel := fun y x => ¬Move A R x y
  have dual (x y : Node) (bad : ¬R x y) : ∃ j, B (next y j) ∧ L (next y j) x := by
    rw [h x y,Round] at bad
    push_neg at bad
    exact bad
  obtain ⟨j,b,l⟩ := dual [] [] miss
  refine ⟨j,b,L,?_,l⟩
  intro y x ne i a
  exact dual _ _ (fun good => ne ⟨i,a,good⟩)

end TreeSep

#print axioms TreeSep.pre_append
#print axioms TreeSep.descend
#print axioms TreeSep.WF.induct
#print axioms TreeSep.Maximal.moves
#print axioms TreeSep.Maximal.fixed
#print axioms TreeSep.Maximal.live
#print axioms TreeSep.Fixed.sim
#print axioms TreeSep.Fixed.unique
#print axioms TreeSep.Sim.transfer
#print axioms TreeSep.Fixed.strict
