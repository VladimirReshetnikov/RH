import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTranslations

/-! Sum a response after translating its input by u on the complete
box. The response need not read the conductor or the translation
vector from its own parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse
  sum_reindex_left_inverse involutionMappedBody involution_mapped_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def perm (s : Bool) : PTm 2 :=
  let q := fstT (var 1)
  let z := sndT (var 1)
  vector q (fstT z) (if s then one else pred q) (var 0) (fstT (sndT z))

private def response (F : PTm 2) : PTm 2 :=
  inst2 F (var 0) (sndT (sndT (sndT (var 1))))

private def pack (q d u y : PTm n) := pairT q (pairT d (pairT u y))
ipra_subst pack

private theorem perm_at (s : Bool) (q d u y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (perm s) i (pack q d u y) ≐ vector q d (if s then one else pred q) i u := by
  cases s <;> ipra_eval [perm,pack,subst_vector]

private theorem response_at (F : PTm 2) (q d u y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (response F) i (pack q d u y) ≐ inst2 F i y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pack q d u y] (response F) ≐ _
  simp only [response,pack,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair]

theorem transport (F G : PTm 2) (q d u x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶
      (inst2 F (var 0) (Syn.shift x) ≐
        inst2 G (vector (Syn.shift q) (Syn.shift d) one (var 0) (Syn.shift u)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF F) (pw q d) x ≐ ap2 (sumF G) (pw q d) y := by
  have p : Γ ⊢[PRAAx] boundedLeftInverse (perm true) (perm false) (pw q d) (pack q d u y) := by
    unfold boundedLeftInverse
    ipra_enter [hi] with [hq] using [subst_pack]
    ipra_rw [perm_at true,perm_at false] using [subst_pack,subst_vector]
    exact .andI (vector_lt _ _ _ _ _ hq) (undo _ _ _ _ hq hi)
  refine Prf.eqTrans ?_ ((sum_reindex_left_inverse (response G) _ _ _ _ p).eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [hi] using [subst_pack]
    rw [involution_mapped_at]
    refine (h.allOpen.wk.impE hi).eqTrans (Prf.eqTrans ?_ (response_at G _ _ _ _ _).eqSymm)
    exact congrInst2 G (perm_at true _ _ _ _ _).eqSymm (.eqRefl _)
  · apply sum_congr_bounded
    ipra_enter [_hi] using [subst_pack]
    exact response_at _ _ _ _ _ _

#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
