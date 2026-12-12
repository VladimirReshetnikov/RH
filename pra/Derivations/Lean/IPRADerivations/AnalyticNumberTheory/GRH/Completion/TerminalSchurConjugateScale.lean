import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedNodes
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums

/-! The conjugated polynomial in the Weil jet is evaluated at a common
complex scalar times the conjugated, permuted signed quadrature node.
Its entire squared radius is computed at the original common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurConjugateScale

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (mul normSq normSq_mul subst_mul subst_normSq)
open GaussianRationalHorner
  (ofGaussian ofGaussian_canonical ofGaussian_represents qmul qmul_canonical
    qmul_represents canonical_unique scalar_congr)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalReciprocal (conjugate norm_conjugate subst_conjugate)
open TerminalSchurGaussianSignedNodes
  (coordinateCode denominator complexSquare complexSquareBody step axisSquareBody code_square)
open PowerSums (mulParam inst2_mulParam sum_mul_param)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledCode (v i z : PTm n) := mul v (conjugate (coordinateCode i z))

def scaledPoint (v B i E z : PTm n) := ofGaussian (scaledCode v i z) (B*denominator E z)

ipra_subst TerminalSchurGaussianSignedNodes.signedNumerator [TerminalSchurGaussianSignedNodes.subst_numerator,
  TerminalSchurGaussianSignedNodes.subst_signAt,ZT.subst_sub,ZT.subst_ofNat,two]
ipra_subst TerminalSchurGaussianSignedNodes.coordinateCode [two,subst_signedNumerator]
ipra_subst scaledCode [subst_coordinateCode]

/-- Readback to multiplication by the true complex scalar observation. -/
theorem at_fraction (v B i E z : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] scaledPoint v B i E z ≐
      qmul (ofGaussian v B) (ofGaussian (conjugate (coordinateCode i z)) (denominator E z)) := by
  let X := conjugate (coordinateCode i z)
  let D := denominator E z
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hE hz
  have h := Common.one_le_mul _ _ hB hD
  exact canonical_unique _ _ (mul v X) (B*D) (ofGaussian_canonical _ _ h) (qmul_canonical _ _) h
    (ofGaussian_represents _ _ h)
    (qmul_represents _ _ v X B D hB hD (ofGaussian_represents _ _ hB) (ofGaussian_represents _ _ hD))

theorem squared_code (v i z : PTm n) (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] normSq (scaledCode v i z) ≐ normSq v*complexSquare i z :=
  (normSq_mul v (conjugate (coordinateCode i z))).eqTrans
    (congrMul (.eqRefl _) ((norm_conjugate _).eqTrans (code_square i z hz)))

theorem squared_point (v B i E z : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) :
    let D := B*denominator E z
    Γ ⊢[PRAAx] RationalArithmetic.represents (qnormSq (scaledPoint v B i E z))
      (ZT.ofNat (normSq v*complexSquare i z)) (D*D) := by
  intro D
  have h : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hB (Common.one_le_mul _ _ hE hz)
  have e := squared_code v i z hz
  exact scalar_congr (.eqRefl _) (ZT.derive (by simpa only [ZT.toZ_ofNat] using natEq e)) (.eqRefl _)
    (qnormSq_represents _ _ _ h (ofGaussian_represents _ _ h))

/-- The permutation code uses the same datum as the scalar and signed word. -/
def scaledSquareBody (σ : PTm 2) : PTm 2 :=
  normSq (scaledCode (fstT (var 1)) σ (sndT (var 1)))

abbrev sourceSquareBody : PTm 2 := complexSquare (var 0) (sndT (var 1))

private theorem scaled_square_at (σ : PTm 2) (v z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledSquareBody σ) i (pairT v z) ≐
      normSq (scaledCode v (inst2 σ i (pairT v z)) z) := by
  simp only [scaledSquareBody,inst2,subst_scaledCode,subst_normSq,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_congr (normSq (scaledCode (var 0) (var 1) (var 2)) : PTm 3) with
    [fst_pair v z,.eqRefl _,snd_pair v z]

/-- The squared numerator summed over the original permuted conjugate
coordinates is the scalar's square times the original signed radius. -/
theorem total (σ τ : PTm 2) (v z J : PTm n)
    (hz : Γ ⊢[PRAAx] le one (step z))
    (range : Γ ⊢[PRAAx] Permutation.rangeAll σ J (pairT v z))
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ J (pairT v z))
    (returns : Γ ⊢[PRAAx] Permutation.retAll σ τ J (pairT v z)) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledSquareBody σ)) J (pairT v z) ≐
      normSq v*ap2 (sumF axisSquareBody) (two*J) z := by
  let X := pairT v z
  let F := Permutation.FS sourceSquareBody σ
  let c : PTm 1 := normSq (fstT (var 0))
  have at_scalar : Syn.subst ![X] c = normSq (fstT X) := by simp [c,subst_normSq]
  have read_source {m : ℕ} {Δ : List (Fm PTm m)} (a b i : PTm m) :
      Δ ⊢[PRAAx] inst2 sourceSquareBody i (pairT a b) ≐ complexSquare i b := by
    simp only [sourceSquareBody,inst2,TerminalSchurGaussianSignedNodes.subst_complexSquare,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (complexSquare (var 0) (var 1) : PTm 2) with [.eqRefl _,snd_pair a b]
  have rows : Γ ⊢[PRAAx] ap2 (sumF (scaledSquareBody σ)) J X ≐ ap2 (sumF (mulParam c F)) J X := by
    apply sum_congr_bounded
    ipra_enter [hi] with [hz] using [X,TerminalSchurGaussianSignedNodes.subst_step,one]
    let a := Syn.shift v
    let b := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift J) :: Γ.map Fm.shift
    have hzs : Δ ⊢[PRAAx] le one (step b) := hz
    change Δ ⊢[PRAAx] inst2 (scaledSquareBody σ) i (pairT a b) ≐ inst2 (mulParam c F) i (pairT a b)
    rw [inst2_mulParam,Permutation.inst2_FS]
    have eq : Syn.subst ![pairT a b] c = normSq (fstT (pairT a b)) := by simp [c,subst_normSq]
    rw [eq]
    have read := read_source (Δ := Δ) a b (inst2 σ i (pairT a b))
    have factor : Δ ⊢[PRAAx] normSq (fstT (pairT a b)) ≐ normSq a := by
      ipra_congr (normSq (var 0) : PTm 1) with [fst_pair a b]
    exact (scaled_square_at σ a b i).eqTrans ((squared_code a _ b hzs).eqTrans
      (congrMul factor read).eqSymm)
  have factor : Γ ⊢[PRAAx] normSq (fstT X) ≐ normSq v := by
    ipra_congr (normSq (var 0) : PTm 1) with [fst_pair v z]
  have reindex := LeanProofs.IPRA.AnalyticNumberTheory.Totatives.sum_perm (f := sourceSquareBody) range inverse returns
  have read : Γ ⊢[PRAAx] ap2 (sumF sourceSquareBody) J X ≐ ap2 (sumF complexSquareBody) J z := by
    apply sum_congr_bounded
    ipra_enter [_hi]
    simpa only [X,Syn.shift,subst_pairT,complexSquareBody,inst2,TerminalSchurGaussianSignedNodes.subst_complexSquare,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (read_source (Syn.shift v) (Syn.shift z) (var 0))
  have scaled := sum_mul_param (Γ := Γ) c F J X
  rw [at_scalar] at scaled
  exact rows.eqTrans (scaled.eqTrans
    (congrMul factor (reindex.eqTrans (read.eqTrans (TerminalSchurGaussianSignedNodes.total_square J z)))))

/-- A cleared squared bound on the common scale gives the required
ball bound for the polynomial argument, at the literal permuted node. -/
theorem radius_guard (σ τ : PTm 2) (v z J B T S : PTm n)
    (hz : Γ ⊢[PRAAx] le one (step z))
    (range : Γ ⊢[PRAAx] Permutation.rangeAll σ J (pairT v z))
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ J (pairT v z))
    (returns : Γ ⊢[PRAAx] Permutation.retAll σ τ J (pairT v z))
    (scalar : Γ ⊢[PRAAx] le (normSq v*S) (T*(B*B))) :
    let R := ap2 (sumF axisSquareBody) (two*J) z
    Γ ⊢[PRAAx] le (ap2 (sumF (scaledSquareBody σ)) J (pairT v z)*S) (T*R*(B*B)) := by
  intro R
  have read := total σ τ v z J hz range inverse returns
  have cleared := mul_le_mul_right R scalar
  refine le_congr ?_ (by ipra_ring) cleared
  exact (by ipra_ring : Γ ⊢[PRAAx] (normSq v*S)*R ≐ (normSq v*R)*S).eqTrans
    (congrMul read.eqSymm (.eqRefl S))

#print axioms squared_point
#print axioms total
#print axioms radius_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurConjugateScale
