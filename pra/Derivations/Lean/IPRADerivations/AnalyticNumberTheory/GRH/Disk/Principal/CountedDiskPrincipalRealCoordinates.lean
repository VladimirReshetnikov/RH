import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalOrdinateBand

/-! The projection of an actual contour point onto the real axis at
exactly the same abscissa and raw Gaussian denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRealCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open ComplexLogarithmRemainder (re im normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (re_sub im_sub)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qsub_represents bounded_of_same_denominator bounded_of_cleared)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative real_from_radius)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open PrincipalPoleOrdinateFloor (height)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At an abscissa in [1/2,1], the real vertex leaves at least half
a unit of the prescribed centered chart radius. -/
theorem half_gap (J a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] bounded (centeredVertex J b zero a zero) (monus (num 8*anchor J) (num 4)) (num 8) := by
  let A := anchor J
  let T := monus (b*A) a
  let V := vertexNumerator J b zero a zero
  let N := monus (num 8*A) (num 4)
  have ab : Γ ⊢[PRAAx] le a (b*A) := le_trans right
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left b (anchor_positive J)))
  have h4 : Γ ⊢[PRAAx] le (num 4) (num 8*A) := le_trans (le_of_eq_add (d := num 4) (by ipra_ring))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) (anchor_positive J)))
  have et := natEq (eq_add_of_le ab)
  have en := natEq (eq_add_of_le h4)
  have s : Γ ⊢[PRAAx] le (num 8*T) (N*b) := by
    ipra_le 4*sl left using
      try dsimp only [T,N]
      try ipra_simps
      linear_combination 8*et-Groth.ι (IPRA.Q.mk Γ b)*en
  have norm : Γ ⊢[PRAAx] normSq V ≐ T*T := by
    apply deriveNat
    dsimp only [V,vertexNumerator,T]
    rw [ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
    dsimp only [ZT.toZ]
    ipra_simps
    dsimp only [A] at et
    have sub : Groth.ι (IPRA.Q.mk Γ a) - Groth.ι (IPRA.Q.mk Γ b)*Groth.ι (IPRA.Q.mk Γ (anchor J)) =
        -Groth.ι (IPRA.Q.mk Γ (monus (b*anchor J) a)) := by linear_combination -et
    rw [sub]
    ring
  have sq := Common.mul_le_mul s s
  apply bounded_of_cleared _ V b N (num 8) hb (Common.one_le_succ _) (centered_vertex_represents J b zero a zero hb)
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] num 8*T*(num 8*T) ≐ num 8*num 8*(T*T)).eqTrans
    (congrMul (.eqRefl _) norm.eqSymm)) (by ipra_ring) sq

/-- The distance to the real projection is bounded by the literal
unsigned imaginary numerator divided by the original raw denominator. -/
theorem vertical_distance (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16)) :
    let b := rawDen z
    let a := realNumerator (anchor J) z
    let tp := imaginaryPositive z
    let tn := imaginaryNegative z
    Γ ⊢[PRAAx] distanceBounded z (centeredVertex J b zero a zero) (height tp tn) b := by
  intro b a tp tn
  let G := rawGaussian z
  let V := vertexNumerator J b zero a zero
  let W := GaussianRootAlgebra.sub G V
  have read := real_from_radius (anchor J) (num 16) z (anchor_positive J) (Common.one_le_succ _) hz
  have e := natEq read.andE₂.andE₂
  have exReal : ZT.toZ Γ (re W) = 0 := by
    rw [re_sub]
    dsimp only [V,vertexNumerator]
    rw [eval_re_code]
    dsimp only [ZT.toZ,a,b,G]
    ipra_simps
    linear_combination e
  have exImag : ZT.toZ Γ (im W) = ZT.toZ Γ (⟨tp,tn⟩ : ZT n) := by
    rw [im_sub]
    dsimp only [V,vertexNumerator]
    rw [eval_im_code]
    dsimp only [ZT.toZ,tp,tn,G,imaginaryPositive,imaginaryNegative]
    ipra_simps
    ring
  have sq : Γ ⊢[PRAAx] normSq W ≐ height tp tn*height tp tn := by
    apply deriveNat
    dsimp only [height]
    rw [normSq_eval (Γ := Γ) W,zabs_sq (⟨tp,tn⟩ : ZT n),exReal,exImag]
    ring
  exact bounded_of_same_denominator read.andE₁
    (qsub_represents _ _ G V b read.andE₁ (raw_represents z) (centered_vertex_represents J b zero a zero read.andE₁))
    (le_congr sq.eqSymm (.eqRefl _) (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRealCoordinates
