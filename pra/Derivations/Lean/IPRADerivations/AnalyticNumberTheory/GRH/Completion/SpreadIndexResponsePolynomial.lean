import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnEnergy
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaStored
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairMirror
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedResponse

/-! # A common polynomial for translated responses

Fix a class and a translate. Apply the filling matrix to the addressed
polynomial vectors before sampling. Local multipliers apply to these
same coefficients at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 11600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open Primes (prime)
open RationalAddressScale (applyRows weighted_apply sample_apply subst_applyRows)
open RationalArithmetic (multiply)
open RationalIntegralColumns (weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalPolynomialDot (value)
open RationalPolynomialMatrix (sample)
open TerminalLatticeCyclic (scale_positive)
open TerminalLatticeSource (observed subst_observed)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRestrictedResponse (responses tests)
open TerminalRestrictedPaths (values paths value_at subst_values)
open TerminalThetaPolynomial (response subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p w E a L m U t i x y r X N b G : PTm n}

def filledResponse (E L U m b N X t : PTm n) :=
  applyRows E L (response U t) X b N (pred m)

def responseSample (E L U m b N X t z : PTm n) :=
  transpose (sample (filledResponse E L U m b N X t) (pred m) X b z) X b

ipra_subst filledResponse [subst_applyRows,subst_response]
ipra_subst responseSample [GaussianRationalRowIndependence.subst_transpose,
  RationalPolynomialMatrix.subst_sample,subst_filledResponse]

theorem local_response (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (he : Γ ⊢[PRAAx] integralRect p (scaleMat w E b N) b N)
    (src : Γ ⊢[PRAAx] tableBounds p a L m (response U t) X N) :
    Γ ⊢[PRAAx] weightedTail p (multiply w a) (filledResponse E L U m b N X t) X zero b (pred m) := by
  refine weighted_apply hp ?_ he
  ipra_rw [← Common.pos_of_one_le hm] using [subst_tableBounds]
  exact src

theorem sampled_address (F L u j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (get (pool F m L u) j) m i ≐
      value (RationalAddressScale.read L j) (pred m) (entry (observed F m u) i) := by
  have h := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  refine (target_congr m i (pool_at F m L u j)).eqTrans
    ((unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans ?_)
  exact GaussianRationalMonicReduction.evaluate_congr
    (RationalPolynomialDeterminantTermsGaussianEmbedding.coefficients_congr (.eqRefl _) h) (.eqRefl _)

theorem sampled_response (F L U u : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] cell (values (selected (pool F m L u) U N G X) m i N X t) y x ≐
      value (RationalAddressScale.read L (cell (response U t) x y)) (pred m) (entry (observed F m u) i) := by
  have e := read_response (pool F m L u) U N G X t x _ ht hx hy
  exact (value_at _ _ _ _ _ _ _ _ hy hx).eqTrans ((target_congr _ _ e).eqTrans (sampled_address _ _ _ _ hi))

theorem sampled_group (F L U u N X : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target
      (cell (TerminalThetaPolynomial.group (selected (pool F m L u) U N G X)) t zero) m i ≐
      value (RationalAddressScale.read L (cell (TerminalThetaPolynomial.group U) t zero)) (pred m)
        (entry (observed F m u) i) :=
  (target_congr m i (read_group _ _ N G X t ht)).eqTrans (sampled_address F L u _ hi)

theorem path_entry (F E L U u : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (hr : Γ ⊢[PRAAx] lt r b) (N : PTm n) :
    Γ ⊢[PRAAx] cell (responseSample E L U m b N X t (entry (observed F m u) i)) r x ≐
      cell (paths (RationalRowSpanGaussianEmbedding.matrix E b N)
        (selected (pool F m L u) U N G X) m i b N X t) r x := by
  let Y := values (selected (pool F m L u) U N G X) m i N X t
  refine (transpose_lookup _ _ _ _ _ hr hx).eqTrans
    (sample_apply E L (response U t) N (pred m) (entry (observed F m u) i) Y hx hr ?_)
  ipra_enter [hy] with [hi,ht,hx] using [Y,subst_values,subst_selected,subst_pool,subst_cell,
    subst_response,subst_observed,RationalPolynomialDot.subst_value,RationalAddressScale.subst_read]
  exact sampled_response _ _ _ _ hi ht hx hy

def responseCost (E L U m b N X t z x : PTm n) :=
  diagonalValue one (responseSample E L U m b N X t z) b zero x

ipra_subst responseCost [subst_diagonalValue,subst_responseSample]

theorem path_energy (F E L U u b N : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] responseCost E L U m b N X t (entry (observed F m u) i) x ≐
      TerminalRestrictedResponse.cost E (selected (pool F m L u) U N G X) m i b N X t x := by
  refine GaussianColumnEnergy.of_cells one zero ?_
  ipra_enter [hr] with [hi,ht,hx] using [subst_cell,subst_responseSample,
    TerminalRestrictedPaths.subst_paths,subst_selected,subst_pool,subst_observed,
    RationalRowSpanGaussianEmbedding.subst_matrix]
  exact path_entry _ _ _ _ _ hi ht hx hr _

def energyAt (E L U m b N G X z R : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  Fm.all (lt (var 0) (Syn.shift (Syn.shift X)) ⟶
    RationalArgmin.rationalLE (responseCost (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift L))
      (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift b))
      (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift X)) (var 1)
      (Syn.shift (Syn.shift z)) (var 0)) (Syn.shift (Syn.shift R))))

ipra_subst energyAt [Syn.shift_subst,Syn.subst_shift,subst_responseCost,RationalArgmin.subst_rationalLE]

theorem tests_of_energy {F u R : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] energyAt E L U m b N G X (entry (observed F m u) i) R) :
    Γ ⊢[PRAAx] tests E (selected (pool F m L u) U N G X) m i b N G X R := by
  unfold tests responses
  ipra_enter [ht,hx] with [hi,h] using [subst_energyAt,subst_selected,subst_pool,subst_observed,
    TerminalRestrictedResponse.subst_cost,RationalArgmin.subst_rationalLE]
  ipra_scope [t,x] sh Δ shifting [F,E,L,U,u,b,N]
  have e := path_energy F' E' L' U' u' b' N' hi ht hx
  refine RationalArgmin.rationalLE_congr e (.eqRefl _) ?_
  ipra_specialize h at t as h₁ with [ht] using [energyAt,subst_responseCost,
    RationalArgmin.subst_rationalLE, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']
  ipra_specialize h₁ at x as h₂ with [hx] using [subst_responseCost, RationalArgmin.subst_rationalLE]
  exact h₂

#print axioms path_energy
#print axioms tests_of_energy
#print axioms local_response
#print axioms sampled_address
#print axioms sampled_response
#print axioms sampled_group
#print axioms path_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
