import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPathLimit

/-! Separate an individual translated response from its support
coefficient. A sharper coefficient bound can be supplied directly,
or read the common bound from the trace observations. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalMetric (bounded qnormSq squaredTolerance)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalConvexSecants (scale)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorCoordinate (selectedRows)
open TerminalGeneratorHankel (images)
open TerminalGeneratorProjection (target)
open TerminalGeneratorTranslate (entries)
open TerminalRestrictedEnergy (allCaps caps contribution)
open TerminalRestrictedPaths (paths)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalThetaPolynomial (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def cost (F U m i b N X t x : PTm n) :=
  diagonalValue w (paths (matrix F b N) U m i b N X t) b zero x

def weights (U m i X W : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  bounded (target (cell (support (Syn.shift U)) (var 0) zero) (Syn.shift m) (Syn.shift i))
    (Syn.shift W) one)

def responses (F U m i b N X t R : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  rationalLE (cost (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift X) (Syn.shift t) (var 0)) (Syn.shift R))

def tests (F U m i b N G X R : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  responses (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift R))

ipra_subst cost
ipra_subst weights [Syn.subst_shift,Syn.shift_subst]
ipra_subst responses [Syn.subst_shift,Syn.shift_subst]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem source_weights (A U m D B i y G X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (src : Γ ⊢[PRAAx] selectedRows A U m D B y G X) :
    Γ ⊢[PRAAx] weights U m i X B := by
  ipra_specialize src at zero as a with [hG] using [selectedRows]
  have e := a.andE₁
  unfold weights
  ipra_enter [hx] with [e,hi]
  ipra_specialize e at (var 0) as v with [hx] using [entries]
  have h := v.andE₂.andE₂.andE₁
  ipra_specialize h at (Syn.shift i) as amp with [hi] using [images]
  exact amp

theorem term (F U m i b N X t x W R : PTm n)
    (hR : Γ ⊢[PRAAx] sign R)
    (hw : Γ ⊢[PRAAx] bounded (target (cell (support U) x zero) m i) W one)
    (he : Γ ⊢[PRAAx] rationalLE (cost F U m i b N X t x) R) :
    Γ ⊢[PRAAx] rationalLE (contribution F U m i b N X t x) (scale (W*W) R) := by
  have tol : Γ ⊢[PRAAx] squaredTolerance W one ≐ natCode (W*W) := by
    unfold squaredTolerance natCode
    ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [.eqRefl (W*W), one_mul one] using [RationalIntegerNormalization.subst_normalize, ZT.subst_ofNat]
  have amp := rationalLE_congr (.eqRefl _) tol hw
  exact transitive (RationalArithmetic.multiply_monotone _ _ _ (norm_nonnegative _) he)
    (multiply_monotone_right _ _ R hR amp)

theorem paths_paid (F U m i b N G X W R : PTm n)
    (hR : Γ ⊢[PRAAx] sign R)
    (hw : Γ ⊢[PRAAx] weights U m i X W)
    (h : Γ ⊢[PRAAx] tests F U m i b N G X R) :
    Γ ⊢[PRAAx] allCaps F U m i b N G X (scale (W*W) R) := by
  unfold allCaps
  ipra_enter [ht] with [hw,h,hR] using [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_specialize h at (var 0) as a with [ht] using [tests]
  unfold caps
  ipra_enter [hx] with [hw,a,hR] using [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_specialize hw at (var 0) as wgt with [hx] using [weights]
  ipra_specialize a at (var 0) as v with [hx] using [responses]
  exact term _ _ _ _ _ _ _ _ _ _ _ hR wgt v

#print axioms source_weights
#print axioms paths_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponse
