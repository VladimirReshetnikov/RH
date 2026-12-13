import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsFinite

/-! Each prime uses a signed lower estimate for the valuation of
each scalar. Their sum bounds the valuation of the diagonal determinant
at the same scale, including for a list of length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalMonicSplitPlaceComparison (diagonal subst_diagonal nonzeroEntries subst_nonzeroEntries
  diagonalValuation subst_diagonalValuation diagonal_determinant_valuation)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (value subst_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGain (tests)
open private value_body_at from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorValues (u : ZB) (p q m S y : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  zle (u.val (var 0) (Syn.shift y))
    (ZT.ofNat (Syn.shift S)*value (Syn.shift p) (entry (Syn.shift q) (var 0))))
ipra_subst factorValues [Syn.subst_shift,Syn.shift_subst]

private def valuePrefix (u : ZB) (p q m S y : PTm n) :=
  zle (u.sum m y) (ZT.ofNat S*diagonalValuation p q m)
ipra_subst valuePrefix

private theorem step (u : ZB) (p q i S y : PTm n)
    (prev : Γ ⊢[PRAAx] valuePrefix u p q i S y)
    (term : Γ ⊢[PRAAx] zle (u.val i y) (ZT.ofNat S*value p (entry q i))) :
    Γ ⊢[PRAAx] valuePrefix u p q (succ i) S y := by
  unfold valuePrefix at prev ⊢
  refine zle_of_comb (zsl prev+zsl term) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_mul,diagonalValuation,ZB.toZ_sum_succ,
    ZT.toZ_eq (value_body_at (Γ := Γ) p q i)]
  ring

theorem sum_factor_values (u : ZB) (p q m S y : PTm n)
    (localValues : Γ ⊢[PRAAx] factorValues u p q m S y) :
    Γ ⊢[PRAAx] zle (u.sum m y) (ZT.ofNat S*diagonalValuation p q m) := by
  change Γ ⊢[PRAAx] valuePrefix u p q m S y
  ipra_induct_upto m (le_QF _ _) using [subst_valuePrefix]
  · unfold valuePrefix
    apply zle_of_toZ zero
    simp only [ZT.toZ_mul,diagonalValuation,ZB.toZ_sum_zero,Q.mk_zero,map_zero]
    ring
  · ipra_step [ih,hi] using [subst_valuePrefix]
    exact step _ _ _ _ _ _ ih (localValues.allOpen.wk.wk.impE hi)

theorem valuation_of_rows (u : ZB) (p q m S y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (localValues : Γ ⊢[PRAAx] factorValues u p q m S y) :
    Γ ⊢[PRAAx] zle (u.sum m y) (ZT.ofNat S*value p (determinant (diagonal q m) m)) := by
  have e := diagonal_determinant_valuation p q m hp hs
  refine PolynomialBisection.zle_congr rfl ?_ (sum_factor_values _ _ _ _ _ _ localValues)
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq e.andE₂]

def rowCharges (u a E : ZB) (c : PTm 1) (q m S h N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    (factorValues u (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift S)
       (pairT (var 0) (Syn.shift x)) ⋏
     zle (ZT.ofNat (Syn.shift h)*(ZT.ofNat (scalarAt c (Syn.shift x))*
       a.val (var 0) (Syn.shift x)-E.val (var 0) (Syn.shift x)))
       (u.sum (Syn.shift m) (pairT (var 0) (Syn.shift x)))))

private theorem apply_values (v b a E : ZT n) (c S h : PTm n)
    (est : Γ ⊢[PRAAx] zle b (ZT.ofNat S*v))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat h*(ZT.ofNat c*a-E)) b) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*v)) (ZT.ofNat h*(E-ZT.ofNat c*a)) := by
  ipra_zle zsl est + zsl pay

theorem tests_of_rows (u a E : ZB) (c : PTm 1) (q m S h N x : PTm n)
    (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (localValues : Γ ⊢[PRAAx] rowCharges u a E c q m S h N x) :
    Γ ⊢[PRAAx] tests a E c (determinant (diagonal q m) m) S h N N x := by
  unfold tests
  ipra_enter [hi,hp] with [hs] using [subst_nonzeroEntries,subst_determinant,subst_diagonal]
  have e := (localValues.allOpen.wk.wk.impE hi).impE hp
  have b := valuation_of_rows _ _ _ _ _ _ hp hs e.andE₁
  exact .andI (.impI (apply_values _ _ _ _ _ _ _ b e.andE₂).wk)
    (.impI (le_lt_absurd _ Prf.hyp0 hi.wk))

#print axioms sum_factor_values
#print axioms valuation_of_rows
#print axioms tests_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
