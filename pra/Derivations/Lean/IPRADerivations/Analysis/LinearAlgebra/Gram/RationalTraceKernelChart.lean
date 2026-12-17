import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelRows

/-! # Factor the original chart on its negative kernel

Drop the hyperbolic summands and keep the integral coordinates.
The inclusion into the middle space applies the similarity only
to the last retained block and appends a zero negative row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (blockDiagMat vcatMat subst_vcatMat)
open RationalBlockPartitions (upper lower split_rows subst_upper subst_lower)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_zero_left
  matMul_zero_right matMul_vcat_left subst_matNeg subst_zeroMat)
open RationalIntegralBlocks (integerRect integer_identity integer_mul integer_zero integer_hcat
  subst_integerRect)
open RationalLocalJacobi (matEq_dim_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N h k a m X d p g t b : PTm n}

def retain (k h a : PTm n) :=
  let w := k+(h+h)
  matMul (keep k h) (upper w a) (k+h) w (w+a)

ipra_subst keep [subst_vcatMat,subst_upper,subst_lower,subst_matNeg,subst_matMul]
ipra_subst retain [subst_keep,subst_matMul,subst_upper]

def includePositive (P k h : PTm n) :=
  vcatMat (blockDiagMat (identityMat k) P k h) (zeroMat h (k+h)) (k+h) h (k+h)

private theorem cut_product (A X b a m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extend A b a) X b (b+a) m)
      (matMul A (matMul (upper b a) X b (b+a) m) b b m) b m := by
  have eq := matEq_trans (matMul_hcat_right (Γ := Γ) A (identityMat b) (zeroMat b a) b b b a)
    (matEq_hcatMat (matMul_id_right A b b) (matMul_zero_right b b a A))
  exact matEq_trans (matMul_congr_left X b (b+a) m (matEq_symm eq))
    (matMul_assoc A _ X b b (b+a) m)

private theorem on_cut (width : Γ ⊢[PRAAx] b ≐ k+(h+h))
    (hz : Γ ⊢[PRAAx] matEq (matMul (lower (k+h) h)
      (matMul (extend (middleChange P N k h) b a) X b (b+a) m) h (k+h+h) m) (zeroMat h m) h m) :
    Γ ⊢[PRAAx] matEq (matMul (extend (middleChange P N k h) b a) X b (b+a) m)
      (matMul (includePositive P k h) (matMul (retain k h a) X (k+h) (b+a) m)
        (k+h+h) (k+h) m) (k+h+h) m := by
  ipra_rw [width] at hz using [subst_matEq,subst_matMul,extend,RationalBlockMatrices.subst_hcatMat,subst_zeroMat]
  ipra_rw [width] using [subst_matEq,subst_matMul,extend,RationalBlockMatrices.subst_hcatMat,subst_zeroMat]
  let w := k+(h+h)
  have cut := cut_product (Γ := Γ) (middleChange P N k h) X w a m
  have eq := add_assoc (Γ := Γ) k h h
  have e := matEq_dim_congr eq.eqSymm (.eqRefl m) cut
  have vanish := matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm e)) hz
  refine matEq_trans e (matEq_trans (keep_on_kernel vanish) (matEq_symm ?_))
  refine matEq_trans (matMul_vcat_left _ _ _ (k+h) h _ m) (matEq_vcatMat ?_ (matMul_zero_left _ _ _ _))
  exact matMul_congr_right _ _ _ _ (matMul_assoc (keep k h) (upper w a) X (k+h) w (w+a) m)

private theorem chart_factor (rank : Γ ⊢[PRAAx] p ≐ k+h) (width : Γ ⊢[PRAAx] d ≐ p+h+(a+a))
    (hz : Γ ⊢[PRAAx] matEq (matMul (rows (middleChange P N k h) p h a).negPart X h d m)
      (zeroMat h m) h m) :
    let z := rows (middleChange P N k h) p h a
    Γ ⊢[PRAAx] integerRect (retain k h (a+a)) p d ⋏
      matEq (matMul (vcatMat z.pos z.negPart p h d) X (p+h) d m)
        (matMul (includePositive P k h) (matMul (retain k h (a+a)) X p d m) (p+h) p m) (p+h) m := by
  intro z
  ipra_rw [width] at hz using [subst_matEq,subst_matMul]
  ipra_rw [width] using [subst_matEq,subst_matMul,subst_vcatMat,subst_integerRect]
  let d₀ := p+h+(a+a)
  let A := middleChange P N k h
  let Y := extend A (p+h) (a+a)
  have bot := matEq_trans (matEq_symm (matMul_assoc (lower p h) Y X h (p+h) d₀ m)) hz
  have split := matMul_congr_left X (p+h) d₀ m (matEq_symm (split_rows (Γ := Γ) Y p h d₀))
  refine .andI ?_ (matEq_trans split ?_)
  · have dim : Γ ⊢[PRAAx] p+h+(a+a) ≐ k+(h+h)+(a+a) :=
      congrAdd ((congrAdd rank (.eqRefl h)).eqTrans (add_assoc k h h)) (.eqRefl _)
    ipra_rw [dim,rank] using [subst_integerRect]
    exact integer_mul (keep_integral k h)
      (integer_hcat (integer_identity _) (integer_zero _ _))
  dsimp only [Y,d₀] at bot ⊢
  ipra_rw [rank] at bot using [subst_matEq,subst_matMul,subst_lower,extend,
    RationalBlockMatrices.subst_hcatMat,subst_zeroMat]
  ipra_rw [rank] using [subst_matEq,subst_matMul,extend,RationalBlockMatrices.subst_hcatMat,subst_zeroMat]
  exact on_cut (add_assoc k h h) bot

theorem retain_on_kernel (rank : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h))
    (hz : Γ ⊢[PRAAx] matEq (matMul (coordinates P N g t h).negPart X h d m) (zeroMat h m) h m) :
    let z := coordinates P N g t h
    let k := monus g one*h
    let W := retain k h (t*h+t*h)
    let b := (g+one)*h
    Γ ⊢[PRAAx] integerRect W (g*h) d ⋏
      matEq (matMul (vcatMat z.pos z.negPart (g*h) h d) X b d m)
        (matMul (includePositive P k h) (matMul W X (g*h) d m) b (g*h) m) b m := by
  intro z k W b
  have eq : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] g*h ≐ k+h := (congrMul eq (.eqRefl h)).eqTrans (by unfold k; ipra_ring)
  have dim : Γ ⊢[PRAAx] b ≐ g*h+h := by unfold b; ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact chart_factor pos size hz

#print axioms retain_on_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
