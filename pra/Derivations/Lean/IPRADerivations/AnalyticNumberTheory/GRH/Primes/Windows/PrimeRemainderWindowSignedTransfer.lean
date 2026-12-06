import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowFloorPayment

/-! Transfer the selected signed inequality to the two ordinary
finite smoothed prime remainders on their own denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowSignedTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open LeanProofs.IPRA.Probability.Variance (ad)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (common_positive totient_positive)
open CenteredGeometricPrimeMoment (Data common harmonicSlope)
open CenteredGeometricPrimeSource (sourceNeg sourcePos)
open CenteredGeometricPrimeWindow (matchingParameters)
open GammaEulerMesh (factorial_positive)
open ComplexLogarithmRemainder (normSq normSq_eval eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product represents represents_congr)
open GaussianRationalMetric (bounded_to_cleared distanceBounded qsub qsub_represents subst_qsub)
open GaussianRootAlgebra (equal_refl re_sub im_sub)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (logNum remainderDen remainderNeg remainderPos smoothedNumerator)
open PrimeRemainderWindowFloorPayment (meshBudget pay_floor_distance)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderWindowRemainderDistance (geometricRemainder integerRemainder remainder_floor_distance)
open PrimeRemainderWindowRowCutoff (rowCutoff rowExponent row_cutoff_bounds row_cutoff_dyadic_lower row_cutoff_power_budget)
open SignedGammaCubicWindowPayment (ceiling_quotient_le_iff)
open RationalHarmonicInterval (horizon)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_radius_represents (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C)
    (hD : Γ ⊢[PRAAx] B*C ≐ D) :
    Γ ⊢[PRAAx] represents (radiusPoint A B) (radiusNumerator (A*C)) D :=
  represents_congr (radius_rescale A B C hB hC) (equal_refl _) hD
    (radius_represents (A*C) (B*C) (positive_product B C hB hC))

/-- Read the upper inequality on the original signed integer
numerators from the exact distance of two real rational differences. -/
theorem signed_radius_upper (ap am B bp bm E U V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (near : Γ ⊢[PRAAx] distanceBounded (qsub (radiusPoint ap B) (radiusPoint am B))
      (qsub (radiusPoint bp E) (radiusPoint bm E)) U V) :
    Γ ⊢[PRAAx] le (V*(E*ap+B*bm)) (V*(E*am+B*bp)+U*(B*E)) := by
  let T := B*E
  let a := qsub (radiusPoint ap B) (radiusPoint am B)
  let b := qsub (radiusPoint bp E) (radiusPoint bm E)
  let p := GaussianRootAlgebra.sub (radiusNumerator (ap*E)) (radiusNumerator (am*E))
  let q := GaussianRootAlgebra.sub (radiusNumerator (bp*B)) (radiusNumerator (bm*B))
  let L := E*ap+B*bm
  let R := E*am+B*bp
  let z : ZT n := ⟨L,R⟩
  have hT : Γ ⊢[PRAAx] le one T := positive_product B E hB hE
  have ar (u : PTm n) : Γ ⊢[PRAAx] represents (radiusPoint u B) (radiusNumerator (u*E)) T :=
    scaled_radius_represents u B E T hB hE (.eqRefl T)
  have br (u : PTm n) : Γ ⊢[PRAAx] represents (radiusPoint u E) (radiusNumerator (u*B)) T :=
    scaled_radius_represents u E B T hE hB (mul_comm E B)
  have aValue : Γ ⊢[PRAAx] represents a p T := qsub_represents _ _ _ _ T hT (ar ap) (ar am)
  have bValue : Γ ⊢[PRAAx] represents b q T := qsub_represents _ _ _ _ T hT (br bp) (br bm)
  have value := qsub_represents a b p q T hT aValue bValue
  have square := bounded_to_cleared _ _ T U V hT hV value near
  have length : Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub p q) ≐ ad L R*ad L R := by
    apply deriveNat
    change _ = Groth.ι (Q.mk Γ (zabs z*zabs z))
    rw [normSq_eval, zabs_sq]
    simp only [p,q,re_sub,im_sub,radiusNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    simp only [z,ZT.toZ,L,R,Q.mk_mul,Q.mk_add,Q.mk_zero,map_zero,map_add,map_mul]
    ring
  have magnitude : Γ ⊢[PRAAx] le (V*ad L R) (U*T) :=
    Common.le_of_sq_le (le_congr ((congrMul (.eqRefl _) length).eqTrans (by ipra_ring))
      (by ipra_ring) square)
  exact le_trans (le_congr (.eqRefl _) (mul_add V R (ad L R)) (mul_le_mul_left V (le_add_ad L R)))
    (add_le_add_left (V*R) magnitude)

/-- Substitute the two ordinary remainder numerators into the exact
selected weighted window, accounting for both integer rounding errors. -/
theorem transfer_signed_inequality (fp fm gp gm Zf Zg P M R S F G U V B A C : PTm n)
    (hZf : Γ ⊢[PRAAx] le one Zf) (hZg : Γ ⊢[PRAAx] le one Zg)
    (hF : Γ ⊢[PRAAx] le one F) (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B)
    (selected : Γ ⊢[PRAAx] le (B*(U*Zg*fp+V*Zf*gm)) (B*(U*Zg*fm+V*Zf*gp)+U*Zg*Zf))
    (fnear : Γ ⊢[PRAAx] distanceBounded (qsub (radiusPoint fp Zf) (radiusPoint fm Zf))
      (qsub (radiusPoint P F) (radiusPoint M F)) A B)
    (gnear : Γ ⊢[PRAAx] distanceBounded (qsub (radiusPoint gp Zg) (radiusPoint gm Zg))
      (qsub (radiusPoint R G) (radiusPoint S G)) C B) :
    Γ ⊢[PRAAx] le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(U+U*A+V*C)*F*G) := by
  let Z := Zf*Zg
  let common := B*F*G*(U*Zg*(fm+fp)+V*Zf*(gp+gm))
  have fbound := signed_radius_upper P M F fp fm Zf A B hF hZf hB (distance_symmetric _ _ _ _ hB fnear)
  have gbound := signed_radius_upper gp gm Zg R S G C B hZg hG hB gnear
  have plus := add_le_add₂ (add_le_add₂ (mul_le_mul_left (U*Zg*G) fbound) (mul_le_mul_left (V*Zf*F) gbound))
    (mul_le_mul_left (F*G) selected)
  have cleared : Γ ⊢[PRAAx] le (Z*(B*(U*G*P+V*F*S))+common)
      (Z*(B*(U*G*M+V*F*R)+(U+U*A+V*C)*F*G)+common) :=
    le_congr (by unfold Z common; ipra_ring) (by unfold Z common; ipra_ring) plus
  exact Common.mul_cancel_le (positive_product _ _ hZf hZg) (le_of_add_le_add_right cleared)

/-- The arithmetic data use the original finite harmonic slope and
provide the two harmonic factorial horizons needed for the floor. -/
def floorSourceReady (data : Data) (x : PTm n) : Fm PTm n :=
  let M := scalarAt data.arithmetic.mesh x
  let L := scalarAt data.arithmetic.horizon x
  let a := scalarAt data.grid.scale x
  let s := scalarAt data.grid.denominator x
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  le one M ⋏ le (horizon (succ s) s M) L ⋏ le (M*pw two (two*(two*X))) L ⋏
    (scalarAt data.logSlope x ≐ harmonicSlope a s M L)

private theorem row_cutoff_congr (g g' : Grid) (i x : PTm n)
    (ha : Γ ⊢[PRAAx] scalarAt g.scale x ≐ scalarAt g'.scale x)
    (hs : Γ ⊢[PRAAx] scalarAt g.denominator x ≐ scalarAt g'.denominator x) :
    Γ ⊢[PRAAx] rowCutoff g i x ≐ rowCutoff g' i x := by
  have weight := congrAp2 powF (.eqRefl (num 3)) ha
  exact congrAp2 quoF (congrAp2 powF (.eqRefl i) (congrAp2 powF weight (congrSucc hs)))
    (congrAp2 powF (.eqRefl i) (congrAp2 powF weight hs))

private theorem paid_row (grid : Grid) (horizonTerm : PTm 1) (data : Data) (i x b : PTm n)
    (parameters : Γ ⊢[PRAAx] matchingParameters grid horizonTerm data x)
    (ready : Γ ⊢[PRAAx] floorSourceReady data x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le (b+num 8) (scalarAt grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hMesh : Γ ⊢[PRAAx] le (meshBudget grid x b) (scalarAt data.arithmetic.mesh x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt horizonTerm x))
    (left : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*pw (scalarAt grid.scale x) two)
      (pw (scalarAt grid.scale x) (num 3)*i))
    (right : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)*i)
      (pw (scalarAt grid.scale x) (num 4)*scalarAt grid.denominator x)) :
    let N := rowCutoff grid i x
    let d := atCutoff data.arithmetic
    let y := pairT N x
    let D := remainderDen d y
    let Z := sourceDenominator data x
    Γ ⊢[PRAAx] le one Z ⋏ le one D ⋏ distanceBounded (geometricRemainder data i x)
      (qsub (radiusPoint (remainderPos d y (scalarAt data.centerNeg x)) D)
        (radiusPoint (remainderNeg d y (scalarAt data.centerPos x)) D)) two (pw (scalarAt grid.scale x) b) := by
  intro N d y D Z
  let xN := rowCutoff data.grid i x
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  let M := scalarAt data.arithmetic.mesh x
  let L := scalarAt data.arithmetic.horizon x
  have aRead := parameters.andE₁
  have sRead := parameters.andE₂.andE₁
  have eRead := congrMul (congrAp2 powF (.eqRefl (num 3)) aRead) (.eqRefl i)
  have bRead := congrAp2 powF (.eqRefl b) aRead
  have hS' := le_congr (.eqRefl one) sRead hS
  have hi' := le_congr (.eqRefl i) parameters.andE₂.andE₂.andE₂ (le_of_lt hi)
  have xCut := row_cutoff_bounds data.grid data.horizon i x hS' hi'
  have hX := le_trans xCut.andE₁ xCut.andE₂
  have exp : Γ ⊢[PRAAx] le (X+one) (two*(two*X)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left X (le_trans hX (le_add_right X (two*X))))
  have horizonCost : Γ ⊢[PRAAx] le (horizon xN one M) L := le_trans
    (mul_le_mul_left M (le_trans (add_le_add_right one xCut.andE₂)
      (le_trans (amplitude_absorb (X+one)) (pw_le_pw_exp (Common.one_le_succ one) exp))))
    ready.andE₂.andE₂.andE₁
  have floor := remainder_floor_distance data i x hS' hi' hq ready.andE₁ ready.andE₂.andE₁
    horizonCost ready.andE₂.andE₂.andE₁ ready.andE₂.andE₂.andE₂
  have meshRead : Γ ⊢[PRAAx] meshBudget grid x b ≐ meshBudget data.grid x b :=
    congrMul bRead (congrAdd (.eqRefl _) (congrMul (.eqRefl two)
      (congrMul (congrAp2 powF (.eqRefl (num 4)) aRead) sRead)))
  have left' := le_congr (congrMul sRead (congrAp2 powF (.eqRefl two) aRead)) eRead left
  have right' := le_congr eRead (congrMul (congrAp2 powF (.eqRefl (num 4)) aRead) sRead) right
  have paid := pay_floor_distance data.grid i x b M _ _ hS' (le_congr (.eqRefl _) aRead ha) ready.andE₁
    (le_congr meshRead (.eqRefl M) hMesh) left' right' floor
  have readN : Γ ⊢[PRAAx] xN ≐ N := (row_cutoff_congr grid data.grid i x aRead sRead).eqSymm
  have actual := congrPairT readN (.eqRefl x)
  have sameValue : Γ ⊢[PRAAx] integerRemainder data i x ≐
      qsub (radiusPoint (remainderPos d y (scalarAt data.centerNeg x)) D)
        (radiusPoint (remainderNeg d y (scalarAt data.centerPos x)) D) := by
    let l := Syn.inst (pairT xN x)
    let r := Syn.inst y
    have point : ∀ j, Γ ⊢[PRAAx] l j ≐ r j := by
      intro j
      refine Fin.cases actual (fun k => .eqRefl (var k)) j
    have value := Prf.eqCongr (σ := l) (σ' := r) (qsub
      (radiusPoint (remainderPos d (var 0) (Syn.shift (scalarAt data.centerNeg x))) (remainderDen d (var 0)))
      (radiusPoint (remainderNeg d (var 0) (Syn.shift (scalarAt data.centerPos x))) (remainderDen d (var 0))) : PTm (n+1)) point
    simpa only [l,r,D,integerRemainder,remainderDen,remainderNeg,remainderPos,smoothedNumerator,logNum,fact,phi,
      subst_qsub,subst_radiusPoint,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_ap2,
      scalarAt,Syn.subst_subst,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using value
  have denomQ := le_congr (.eqRefl one) (at_cutoff_field data.arithmetic.modulus N x).eqSymm hq
  have denomN := le_congr (.eqRefl one) ((at_cutoff_value data.arithmetic N x).eqTrans readN.eqSymm).eqSymm xCut.andE₁
  have denomT := totient_positive (scalarAt d.modulus y) denomQ
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _
    (positive_product _ _ denomT denomN) (factorial_positive _)) (factorial_positive _)
  have hZ : Γ ⊢[PRAAx] le one Z := positive_product _ _
    (positive_product _ _ (common_positive data x) (totient_positive _ hq)) (factorial_positive _)
  exact .andI hZ (.andI hD (distance_congr (.eqRefl _) sameValue (.eqRefl two) bRead.eqSymm paid))

/-- The exact integer cutoff stays between the original selected
window's dyadic lower bound and its upper power of nine. -/
theorem selected_cutoff_window (grid : Grid) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (left : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*pw (scalarAt grid.scale x) two)
      (pw (scalarAt grid.scale x) (num 3)*i))
    (right : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)*i)
      (pw (scalarAt grid.scale x) (num 4)*scalarAt grid.denominator x)) :
    let a := scalarAt grid.scale x
    let N := rowCutoff grid i x
    Γ ⊢[PRAAx] le (pw two (pw a two)) N ⋏ le N (pw (num 9) (pw a (num 4))) := by
  intro a N
  let s := scalarAt grid.denominator x
  let r := rowExponent grid i x
  let e := pw a (num 3)*i
  have har : Γ ⊢[PRAAx] le r (pw a (num 4)) :=
    (ceiling_quotient_le_iff e s (pw a (num 4)) hS).iffMpr
      (le_congr (.eqRefl e) (mul_comm _ _) right)
  have upper := le_trans (row_cutoff_power_budget grid i x hS).andE₁
    (pw_le_pw_exp (Common.one_le_succ (num 8)) har)
  exact .andI (row_cutoff_dyadic_lower grid i (pw a two) x hS left) upper

/-- Read a selected original window row into a single literal integer
cutoff and an inequality for the usual finite centered remainders. -/
theorem selected_integer_remainders (grid : Grid) (horizonTerm : PTm 1) (f g : Data) (i x b U V : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizonTerm f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizonTerm g x)
    (rf : Γ ⊢[PRAAx] floorSourceReady f x) (rg : Γ ⊢[PRAAx] floorSourceReady g x)
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (mf : Γ ⊢[PRAAx] le (meshBudget grid x b) (scalarAt f.arithmetic.mesh x))
    (mg : Γ ⊢[PRAAx] le (meshBudget grid x b) (scalarAt g.arithmetic.mesh x))
    (ha : Γ ⊢[PRAAx] le (b+num 8) (scalarAt grid.scale x))
    (selected :
      let N := scalarAt horizonTerm x
      let a := scalarAt grid.scale x
      let s := scalarAt grid.denominator x
      let t := pw a (num 3)*i
      let B := pw a b
      let Zf := sourceDenominator f x
      let Zg := sourceDenominator g x
      Γ ⊢[PRAAx] lt i N ⋏ (le one s ⋏ ((le (pw a two*s) t ⋏ le t (pw a (num 4)*s)) ⋏
        le (B*(U*Zg*inst2 (sourcePos f) i x+V*Zf*inst2 (sourceNeg g) i x))
          (B*(U*Zg*inst2 (sourceNeg f) i x+V*Zf*inst2 (sourcePos g) i x)+U*Zg*Zf)))) :
    let a := scalarAt grid.scale x
    let B := pw a b
    let N := rowCutoff grid i x
    let y := pairT N x
    let df := atCutoff f.arithmetic
    let dg := atCutoff g.arithmetic
    let F := remainderDen df y
    let G := remainderDen dg y
    let P := remainderPos df y (scalarAt f.centerNeg x)
    let M := remainderNeg df y (scalarAt f.centerPos x)
    let R := remainderPos dg y (scalarAt g.centerNeg x)
    let S := remainderNeg dg y (scalarAt g.centerPos x)
    Γ ⊢[PRAAx] (le (pw two (pw a two)) N ⋏ le N (pw (num 9) (pw a (num 4)))) ⋏
      le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(num 3*U+two*V)*F*G) := by
  intro a B N y df dg F G P M R S
  have hS := selected.andE₂.andE₁
  have left := le_congr (mul_comm _ _) (.eqRefl _) selected.andE₂.andE₂.andE₁.andE₁
  have right := selected.andE₂.andE₂.andE₁.andE₂
  have nearF := paid_row grid horizonTerm f i x b hf rf hS ha hqf mf selected.andE₁ left right
  have nearG := paid_row grid horizonTerm g i x b hg rg hS ha hqg mg selected.andE₁ left right
  have ha' := le_trans (Common.one_le_succ (num 7)) (le_trans (le_add_left (num 8) b) ha)
  have transferred := transfer_signed_inequality _ _ _ _ _ _ P M R S F G U V B two two nearF.andE₁ nearG.andE₁
    nearF.andE₂.andE₁ nearG.andE₂.andE₁ (pw_one_le ha' b)
    selected.andE₂.andE₂.andE₂ nearF.andE₂.andE₂ nearG.andE₂.andE₂
  exact .andI (selected_cutoff_window grid i x hS left right)
    (le_congr (.eqRefl _) (by ipra_ring) transferred)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowSignedTransfer
