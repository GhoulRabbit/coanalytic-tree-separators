import SepShapes

/-!
# Mapping product fibres through the feedback tree
-/
namespace TreeSep
noncomputable section

theorem Same.zero {f g : Real} {n : ℕ} (e : Same f g n) :
    Same (cons 0 f) (cons 0 g) (n+1) := by
  rw [same_iff,pre_cons,pre_cons,same_iff.mp e]

theorem Same.strip {f g : Real} {n : ℕ} (e : Same (cons 0 f) (cons 0 g) (n+1)) :
    Same f g n := fun i h => e (i+1) (Nat.succ_lt_succ h)

theorem product_rich (P Q : Fibre) (z : Real) (T : Tree) (r : Rich (Q z T)) :
    Rich (times P Q z T) := by
  intro f p n
  obtain ⟨k,h⟩ := r (snd f) p.2 n
  refine ⟨k,fun b => ?_⟩
  obtain ⟨g,q,s,large⟩ := h b
  refine ⟨zip (fst f) g,?_,?_,?_⟩
  · simpa only [times,fst_zip,snd_zip] using And.intro p.1 q
  · simpa only [zip_parts] using (Same.self (fst f) n).zip s
  exact lt_of_lt_of_le large (Nat.right_le_pair (fst f k) (g k))

theorem feedback_rich {P : Fibre} (p : Closed P) (z : Real)
    (r : Rich (P z (feedback P z))) : Rich (Path (feedback P z)) := by
  intro f h n
  obtain ⟨e,u⟩ := decode_path p h
  obtain ⟨i,v⟩ := r _ u n
  refine ⟨i+1,fun b => ?_⟩
  obtain ⟨g,k,s,large⟩ := v b
  have h0 := s.zero
  rw [← e] at h0
  exact ⟨_,(encode_path p g).mpr k,h0.cut n.le_succ,large⟩

theorem feedback_copy {P Q : Fibre} (p : Closed P) (q : Closed Q) (z : Real)
    (a : ∃ f, P z (feedback (times P Q) z) f)
    (b : ∃ g, Q z (feedback (times P Q) z) g)
    (r : Rich (Q z (feedback (times P Q) z))) :
    BaireCopy (feedback (times P Q) z) := by
  apply (feedback_rich (p.times q) z (product_rich P Q _ _ r)).homeomorphism
  obtain ⟨f,pf⟩ := a
  obtain ⟨g,qg⟩ := b
  intro wf
  apply wf
  refine ⟨_,(encode_path (p.times q) (zip f g)).mpr ?_⟩
  simpa only [times,fst_zip,snd_zip] using And.intro pf qg

def place (K : Tree) (Q : Fibre) := times (fun _ _ => Path K) Q

theorem feedback_shape (K : Tree) {Q : Fibre} (q : Closed Q) (z : Real)
    (one : ∃! g, Q z (feedback (place K Q) z) g) :
    SameSpace K (feedback (place K Q) z) := by
  obtain ⟨g,pg,only⟩ := one
  have cp : Closed (place K Q) := (closed_paths K).times q
  let send := fun f => cons 0 (zip f g)
  have readback (f : Real) : fst (tail (send f)) = f := fst_zip f g
  refine ⟨Path K,_,send,Chart.id _,?_,?_,?_,?_,?_⟩
  · intro f pf
    apply (encode_path cp _).mpr
    simpa only [place,times,fst_zip,snd_zip] using And.intro pf pg
  · intro f pf
    obtain ⟨e,w⟩ := decode_path cp pf
    refine ⟨fst (tail f),w.1,?_⟩
    unfold send
    rw [← only (snd (tail f)) w.2,zip_parts]
    exact e.symm
  · intro f h _ _ eq
    rw [← readback f,← readback h,eq]
  · exact fun _ _ n => ⟨n,fun _ _ e => (e.zip (Same.self g n)).zero.cut n.le_succ⟩
  · intro f _ n
    refine ⟨n+1,fun h _ e => ?_⟩
    have u : Same (cons 0 (zip h g)) (cons 0 (zip f g)) (n+1) := e
    simpa only [fst_zip] using u.strip.fst

theorem free_rich : Rich (fun _ => True) := by
  intro f _ n
  refine ⟨n,fun b => ⟨Function.update f n (b+1),trivial,?_,?_⟩⟩
  · intro i hi
    exact Function.update_of_ne (Nat.ne_of_lt hi) _ _
  · simp

end
end TreeSep

#print axioms TreeSep.Same.zero
#print axioms TreeSep.Same.strip
#print axioms TreeSep.product_rich
#print axioms TreeSep.feedback_rich
#print axioms TreeSep.feedback_copy
#print axioms TreeSep.feedback_shape
#print axioms TreeSep.free_rich
