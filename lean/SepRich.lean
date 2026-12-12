import SepRecords

/-!
# The three possible witness spaces

A well-founded opponent permits at most one certificate. An infinite
path through the opponent supplies an unbounded free coordinate after
each finite observation, provided some certificate is present.
-/
namespace TreeSep
noncomputable section

def canonical (A B : Tree) : Real :=
  let l := fun x y => select (fun i => A (next x i) ∧ Maximal A B (next x i) y)
  let r := fun x y => select (fun j => B (next y j) ∧ l x (next y j) = 0)
  assign l r (fun _ => 0) (fun _ _ => 0)

variable {A B : Tree} {f : Real}

theorem canonical_win (A B : Tree) (x y : Node) :
    win (canonical A B) x y ↔ Maximal A B x y := by
  simp only [win,canonical,setR,(selected _).none]
  rw [Maximal.fixed A B x y]
  unfold Round Move
  simp only [not_and,not_forall,not_not,exists_prop]

theorem canonical_main (A B : Tree) : Play A B (canonical A B) := by
  constructor
  · intro x y
    have e (i : ℕ) : (canonical A B (R (next x i) y) = 0) ↔
        Maximal A B (next x i) y := canonical_win A B _ _
    simp only [e]
    simp only [canonical,setL]
    exact selected _
  intro x y
  simp only [canonical,setL,setR]
  exact selected _

theorem canonical_cert (e : Maximal A B [] []) : Cert A B (canonical A B) := by
  refine ⟨canonical_main _ _,(canonical_win A B [] []).mpr e,fun i => ?_⟩
  simp [canonical]

theorem from_path {a : Real} (h : Path A a) (B : Tree) :
    Cert A B (canonical A B) :=
  canonical_cert (Maximal.live (live_root.mpr ⟨a,h⟩) B [])

theorem Cert.pull (down : Down A) (h : Cert A B f) {b : Real} (k : Path B b) :
    ∃ a, Path A a :=
  h.1.fixed.sim.transfer down h.2.1 (live_root.mpr ⟨b,k⟩)

theorem absent {A B : Tree} (h : ¬∃ f, Cert A B f) : Strict A B :=
  (Maximal.fixed A B).strict (fun e => h ⟨_,canonical_cert e⟩)

def Rich (P : Real → Prop) :=
  ∀ f, P f → ∀ n, ∃ k, ∀ b, ∃ g, P g ∧ Same g f n ∧ b < g k

def channel (n : ℕ) := match loc.symm n with
  | .inr (.inr (.inl i)) => i
  | .inr (.inr (.inr (i,_))) => i
  | _ => 0

def change (f b : Real) (i u : ℕ) : Real :=
  assign (fun x y => f (L x y)) (fun x y => f (R x y))
    (fun k => if k = i then u+1 else f (tag k))
    (fun k j => if k = i then b j else f (cell k j))

theorem change_safe (h : Cert A B f) {b : Real} (path : Path B b) (i u : ℕ) :
    Cert A B (change f b i u) := by
  refine ⟨?_,?_,fun k => ?_⟩
  · simpa only [Play,change,setL,setR] using h.1
  · simpa only [win,change,setR] using h.2.1
  by_cases e : k = i
  · subst k
    have eq : lane (change f b i u) i = b := by
      funext j
      simp [lane,change]
    rw [eq]
    simpa [change] using path
  have eq : lane (change f b i u) k = lane f k := by
    funext j
    simp [lane,change,e]
  rw [eq]
  simpa only [change,setTag,setCell,if_neg e] using h.2.2 k

theorem change_same (f b : Real) {i n : ℕ} (large : (Finset.range n).sup channel < i) (u : ℕ) :
    Same (change f b i u) f n := by
  intro k hk
  obtain ⟨q,rfl⟩ := loc.surjective k
  have e : channel (loc q) ≠ i := by
    have le := Finset.le_sup (f:=channel) (Finset.mem_range.mpr hk)
    exact Ne.symm (Nat.ne_of_gt (lt_of_le_of_lt le large))
  rcases q with ⟨x,y⟩ | ⟨x,y⟩ | j | ⟨j,z⟩
  · exact setL _ _ _ _ x y
  · exact setR _ _ _ _ x y
  · simp [channel] at e
    change assign _ _ _ _ (tag j) = _
    rw [setTag,if_neg e]
    rfl
  simp [channel] at e
  change assign _ _ _ _ (cell j z) = _
  rw [setCell,if_neg e]
  rfl

theorem branch_rich (A : Tree) {b : Real} (path : Path B b) : Rich (Cert A B) := by
  intro f h n
  let i := (Finset.range n).sup channel + 1
  refine ⟨tag i,fun u =>
    ⟨change f b i u,change_safe h path i u,change_same f b (Nat.lt_succ_self _) u,?_⟩⟩
  simp [change]

end
end TreeSep

#print axioms TreeSep.canonical_win
#print axioms TreeSep.canonical_main
#print axioms TreeSep.canonical_cert
#print axioms TreeSep.from_path
#print axioms TreeSep.Cert.pull
#print axioms TreeSep.absent
#print axioms TreeSep.change_safe
#print axioms TreeSep.change_same
#print axioms TreeSep.branch_rich
