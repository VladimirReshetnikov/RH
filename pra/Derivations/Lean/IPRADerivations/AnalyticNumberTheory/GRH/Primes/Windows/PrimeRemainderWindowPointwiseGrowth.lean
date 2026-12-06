import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowRowCutoff
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper

/-! Pay the original centered prime growth at each actual row by its
own cutoff, keeping the original common arithmetic denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowPointwiseGrowth

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (scaled_dyadic_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMass (largePower prime_body_prefix_majorant)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (totient_positive)
open CenteredGeometricPrimeMoment (Data common hData)
open CenteredGeometricPrimeSource (sourceNeg sourcePos source_neg_at source_pos_at)
open GeometricPrimeCoefficientMass (coefficient_prefix_mass_bound)
open PrimeRemainderGeometricHinge (arithmeticCoefficient hingeBody hingeMatrix lastCutoff packed_denominator_at
  packed_horizon_at packed_scale_at packedGrid packedPrimeHinge primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderWindowRowCutoff (large small rowCutoff rowExponent row_cutoff_bounds row_cutoff_gap row_cutoff_power_budget)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

private theorem subst_rowCutoff {m : ℕ} (σ : Fin n → PTm m) (data : Data) (i x : PTm n) :
    Syn.subst σ (rowCutoff data.grid i x) = rowCutoff data.grid (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [rowCutoff, small, large, pw, quo, subst_ap2, PTm.subst_num, PTm.subst_succ, subst_scalarAt]

/-- The literal clipped row keeps the original integer coefficient,
the common large-base power, and the exact rational cutoff gap. -/
theorem original_hinge_cell_readback (data : Data) (i j x : PTm n) :
    let N := scalarAt data.horizon x
    let u := large data.grid x
    let v := small data.grid x
    Γ ⊢[PRAAx] inst3 (hingeMatrix (originalHinge data.grid data.horizon (hData data))) i j x ≐
      (inst2 (arithmeticCoefficient (hData data)) j x*pw u (monus N i))*monus (pw u i) (j*pw v i) := by
  intro N u v
  let h := originalHinge data.grid data.horizon (hData data)
  let g := packedGrid data.grid
  let y := pairT j x
  have read : inst3 (hingeMatrix h) i j x = inst2 (hingeBody h) i y := by
    simp only [hingeMatrix, inst3, y, subst_inst2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have eval : inst2 (hingeBody h) i y = (inst2 h.weight i y*
      pw (scalarAt h.largeBase y) (monus (scalarAt h.horizon y) i))*
      monus (pw (scalarAt h.largeBase y) i) (scalarAt h.primePower y*pw (scalarAt h.smallBase y) i) := by
    change Syn.subst ![i,y]
      ((h.weight*pw (scalarAt h.largeBase (var 1)) (monus (scalarAt h.horizon (var 1)) (var 0)))*
        monus (pw (scalarAt h.largeBase (var 1)) (var 0))
          (scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))) = _
    simp only [inst2, PTm.subst_mul, PTm.subst_monus, pw, subst_ap2, subst_scalarAt,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair j x
  have ha : Γ ⊢[PRAAx] scalarAt g.scale y ≐ scalarAt data.grid.scale x := by
    rw [packed_scale_at]
    exact Prf.eqCongr data.grid.scale (fun _ => hx)
  have hden : Γ ⊢[PRAAx] scalarAt g.denominator y ≐ scalarAt data.grid.denominator x := by
    rw [packed_denominator_at]
    exact Prf.eqCongr data.grid.denominator (fun _ => hx)
  have smallRead : scalarAt h.smallBase y = small g y := by
    simp only [h, originalHinge, primeRemainderHinge, primeHinge, small, g, packedGrid,
      scalarAt, pw, subst_ap2, PTm.subst_num]
  have largeRead : scalarAt h.largeBase y = large g y := by
    simp only [h, originalHinge, primeRemainderHinge, primeHinge, large, g, packedGrid,
      scalarAt, pw, subst_ap2, PTm.subst_succ, PTm.subst_num]
  have pRead : Γ ⊢[PRAAx] scalarAt h.primePower y ≐ j := by
    simpa only [h, originalHinge, primeRemainderHinge, primeHinge, scalarAt, subst_fstT, Syn.subst_var, y]
      using (fst_pair (Γ := Γ) j x)
  have lo : Γ ⊢[PRAAx] scalarAt h.smallBase y ≐ small data.grid x :=
    smallRead ▸ congrAp2 powF (congrAp2 powF (.eqRefl _) ha) hden
  have hi : Γ ⊢[PRAAx] scalarAt h.largeBase y ≐ large data.grid x :=
    largeRead ▸ congrAp2 powF (congrAp2 powF (.eqRefl _) ha) (congrSucc hden)
  have horizonRead : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ N := by
    change Γ ⊢[PRAAx] scalarAt (packedPrimeHinge data.grid data.horizon).horizon y ≐ N
    rw [packed_horizon_at]
    exact Prf.eqCongr data.horizon (fun _ => hx)
  let c := arithmeticCoefficient (hData data)
  have coefficient : Γ ⊢[PRAAx] inst2 h.weight i y ≐ inst2 c j x := by
    change Γ ⊢[PRAAx] Syn.subst ![i,y] (inst2 c (fstT (var 1)) (sndT (var 1))) ≐ inst2 c j x
    simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
    exact congrInst2 c (fst_pair j x) (snd_pair j x)
  rw [read, eval]
  exact congrMul (congrMul coefficient (congrAp2 powF (congrMonus horizonRead (.eqRefl i)) hi))
    (congrMonus (congrAp2 powF (.eqRefl i) hi) (congrMul pRead (congrAp2 powF (.eqRefl i) lo)))

/-- Entries above the cutoff of the actual row vanish on the original
full hinge, with all original coefficient and horizon fields. -/
theorem original_hinge_zero_above_row_cutoff (data : Data) (i j x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hj : Γ ⊢[PRAAx] lt (rowCutoff data.grid i x) j) :
    Γ ⊢[PRAAx] inst3 (hingeMatrix (originalHinge data.grid data.horizon (hData data))) i j x ≐ zero :=
  (original_hinge_cell_readback data i j x).eqTrans
    ((congrMul (.eqRefl _) (row_cutoff_gap data.grid i j x hS hj)).eqTrans (mul_zero _))

/-- Every index beyond the literal row cutoff gives a zero summand. -/
theorem original_hinge_zero_suffix (data : Data) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x)) :
    let K := succ (rowCutoff data.grid i x)
    let h := originalHinge data.grid data.horizon (hData data)
    Γ ⊢[PRAAx] Fm.all
      (inst2 (rowB (hingeMatrix h)) (Syn.shift K+var 0) (Syn.shift (pairT i x)) ≐ zero) := by
  intro K h
  refine .allI ?_
  let t := Syn.shift i
  let y := Syn.shift x
  let Z := rowCutoff data.grid t y
  let j : PTm (n+1) := succ Z+var 0
  let Δ := Γ.map Fm.shift
  have cut : Syn.shift K = succ Z := by
    simp only [K, Z, t, y, Syn.shift, PTm.subst_succ, subst_rowCutoff]
  rw [cut, show Syn.shift (pairT i x) = pairT t y by simp only [t,y,Syn.shift,subst_pairT], inst2_rowB]
  have shiftS : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator y) := by
    simpa only [Δ, y, Syn.shift, subst_scalarAt, Fm.shift] using Order.shift_one_le hS
  have outside : Δ ⊢[PRAAx] lt Z j := le_add_right (succ Z) (var 0)
  exact (congrInst3 (Γ := Δ) (hingeMatrix h) (fst_pair t y) (.eqRefl j) (snd_pair t y)).eqTrans
    (original_hinge_zero_above_row_cutoff data t j y shiftS outside)

/-- A cutoff bounded by 9^r has harmonic logarithm at most 4r,
on the original denominator F. -/
theorem harmonic_log_at_row_power (M F X r : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hR : Γ ⊢[PRAAx] le X (pw (num 9) r)) :
    Γ ⊢[PRAAx] le (logNum M F X) (num 4*r*F) := by
  have literal : Γ ⊢[PRAAx] le (num 9) (num 16) := le_of_eq_add (d := num 7) (by ipra_ring)
  have base : Γ ⊢[PRAAx] le (num 9) (pw two (num 4)) :=
    le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm literal
  have dyadic : Γ ⊢[PRAAx] le X (pw two (num 4*r)) :=
    le_trans hR (le_congr (.eqRefl _) (pw_pow two (num 4) r) (pw_le_pw r base))
  have mx : Γ ⊢[PRAAx] le M (M*X) :=
    le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hX)
  have read : Γ ⊢[PRAAx] S M F+logNum M F X ≐ S (M*X) F :=
    (eq_add_of_le (S_mono F mx)).eqSymm
  have top := le_trans (S_mono F (mul_le_mul_left M dyadic)) (scaled_dyadic_bounds M F (num 4*r)).andE₁
  exact le_of_add_le_add_right
    (le_congr ((add_comm (logNum M F X) (S M F)).eqTrans read).eqSymm (add_comm _ _) top)

/-- The original clipped prime row, on its full common denominator,
has a linear numerator bound in the physical row position. -/
theorem prime_row_linear_growth (data : Data) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*scalarAt (lastCutoff data.grid data.horizon) x)
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x))) (scalarAt data.arithmetic.horizon x)) :
    let S := scalarAt data.grid.denominator x
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (S*inst2 (CenteredGeometricPrimeSource.primeBody data) i x) ((common data x*F)*(num 16*(S+A*i))) := by
  intro s A F
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  let Z := rowCutoff data.grid i x
  let r := rowExponent data.grid i x
  let M := scalarAt data.arithmetic.mesh x
  let W := largePower data x
  have cut := row_cutoff_bounds data.grid data.horizon i x hS hi
  have power := row_cutoff_power_budget data.grid i x hS
  have main := prime_body_prefix_majorant data i (succ Z) x hi (Order.succ_le_succ cut.andE₂)
    (original_hinge_zero_suffix data i x hS)
  have hL' : Γ ⊢[PRAAx] le (M*Z) (scalarAt data.arithmetic.horizon x) :=
    le_trans (mul_le_mul_left M cut.andE₂) hL
  have hCheb' : Γ ⊢[PRAAx] le (M*pw two (two*(two*Z))) (scalarAt data.arithmetic.horizon x) :=
    le_trans (mul_le_mul_left M (pw_le_pw_exp (Common.one_le_succ one) (mul_le_mul_left two
      (mul_le_mul_left two cut.andE₂)))) hCheb
  have mass := coefficient_prefix_mass_bound (hData data) x Z cut.andE₁ cut.andE₂ hM hL' hCheb'
  have log := harmonic_log_at_row_power M F Z r cut.andE₁ power.andE₁
  have linear : Γ ⊢[PRAAx] le (inst2 (CenteredGeometricPrimeSource.primeBody data) i x) ((common data x*F)*(num 8*(r+one))) := by
    have prefixBound := le_trans mass (mul_le_mul_left (two*fact X) (add_le_add_right (num 4*F) log))
    have layout : Γ ⊢[PRAAx] W*((two*fact X)*(num 4*r*F+num 4*F)) ≐
        (common data x*F)*(num 8*(r+one)) := by
      have read : Γ ⊢[PRAAx] fact X*W ≐ common data x := .eqRefl _
      exact (by ipra_ring : Γ ⊢[PRAAx] W*((two*fact X)*(num 4*r*F+num 4*F)) ≐
        (fact X*W*F)*(num 8*(r+one))).eqTrans (congrMul (congrMul read (.eqRefl F)) (.eqRefl _))
    exact le_trans main (le_congr (.eqRefl _) layout (mul_le_mul_left W prefixBound))
  have rate : Γ ⊢[PRAAx] le (s*num 8*(r+one)) (num 16*(s+A*i)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 8) (add_le_add₂ power.andE₂ (le_add_right s (A*i))))
  exact le_trans (mul_le_mul_left s linear)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (common data x*F) rate))

/-- Both original unsigned columns obey the normalized linear growth
bound needed by the prime window. -/
theorem original_row_linear_growth (data : Data) (i x C : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*scalarAt (lastCutoff data.grid data.horizon) x)
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x))) (scalarAt data.arithmetic.horizon x))
    (center : Γ ⊢[PRAAx] le (scalarAt data.centerNeg x+scalarAt data.centerPos x)
      (fact (scalarAt data.arithmetic.horizon x)*C))
    (slope : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*scalarAt data.logSlope x)
      (pw (scalarAt data.grid.scale x) (num 3)*fact (scalarAt data.arithmetic.horizon x))) :
    let S := scalarAt data.grid.denominator x
    let A := pw (scalarAt data.grid.scale x) (num 3)
    Γ ⊢[PRAAx] le (S*(inst2 (sourcePos data) i x+inst2 (sourceNeg data) i x))
      (sourceDenominator data x*((num 17+C)*(S+A*i))) := by
  intro s A
  let D := common data x
  let q := scalarAt data.arithmetic.modulus x
  let H := phi q
  let F := fact (scalarAt data.arithmetic.horizon x)
  let Z := sourceDenominator data x
  let R := s+A*i
  let cp := scalarAt data.centerPos x
  let cm := scalarAt data.centerNeg x
  let L := scalarAt data.logSlope x
  let P := inst2 (CenteredGeometricPrimeSource.primeBody data) i x
  have hH := totient_positive q hq
  have factor : Γ ⊢[PRAAx] D*H*F ≐ Z := .eqRefl _
  have head : Γ ⊢[PRAAx] le (s*H*P) (Z*(num 16*R)) :=
    le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] H*((D*F)*(num 16*R)) ≐ (D*H*F)*(num 16*R)).eqTrans
        (congrMul factor (.eqRefl _)))
      (mul_le_mul_left H (prime_row_linear_growth data i x hS hi hM hL hCheb))
  have charge : Γ ⊢[PRAAx] le (s*D*H*(cm+cp)) (Z*(C*R)) :=
    le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] (D*H)*(R*(F*C)) ≐ (D*H*F)*(C*R)).eqTrans
        (congrMul factor (.eqRefl _)))
      (mul_le_mul_left (D*H) (Common.mul_le_mul (le_add_right s (A*i)) center))
  have log : Γ ⊢[PRAAx] le (s*D*L*i) (Z*R) := by
    have bound := Common.mul_le_mul (mul_le_mul_right i slope) hH
    have lower : Γ ⊢[PRAAx] le (D*((s*L)*i)) (D*((A*F)*i*H)) :=
      mul_le_mul_left D (le_congr (Common.mul_one_right _) (.eqRefl _) bound)
    have re : Γ ⊢[PRAAx] D*((A*F)*i*H) ≐ Z*(A*i) :=
      (by ipra_ring : Γ ⊢[PRAAx] D*((A*F)*i*H) ≐ (D*H*F)*(A*i)).eqTrans (congrMul factor (.eqRefl _))
    exact le_trans (le_congr (by ipra_ring) re lower) (mul_le_mul_left Z (le_add_left _ _))
  have readP : Γ ⊢[PRAAx] inst2 (sourcePos data) i x ≐ H*P+D*H*cm := source_pos_at data i x
  have readM : Γ ⊢[PRAAx] inst2 (sourceNeg data) i x ≐ D*(L*i+H*cp) := source_neg_at data i x
  have listed : Γ ⊢[PRAAx] s*(inst2 (sourcePos data) i x+inst2 (sourceNeg data) i x) ≐
      (s*H*P+s*D*H*(cm+cp))+s*D*L*i :=
    (congrMul (.eqRefl s) (congrAdd readP readM)).eqTrans (by ipra_ring)
  have paid : Γ ⊢[PRAAx] le (s*(inst2 (sourcePos data) i x+inst2 (sourceNeg data) i x)) (Z*((num 17+C)*R)) :=
    le_congr listed.eqSymm (by ipra_ring) (add_le_add₂ (add_le_add₂ head charge) log)
  exact paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowPointwiseGrowth
