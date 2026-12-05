import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeClippedRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass

/-! Sum the clipped recurrence over the literal prime arithmetic
coefficients. Rows outside the active cutoff pay zero. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeWeightedRecurrence

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderGeometricHinge (Hinge primeHinge hingeBody positiveBody negativeBody crossing
  crossing_le packedGrid packedPrimeHinge packed_horizon_at packed_scale_at packed_denominator_at packed_order_at
  integerMassBody integer_mass_at weightedIntegerMassBody weighted_integer_mass_at
  arithmeticCoefficient primeRemainderHinge momentNumerator prime_remainder_weighted_integer_mass sum_hinge_split)
open GeometricMomentBoundary (primeGeometry pointwiseProduct indexPower weightBody)
open GeometricMomentRecurrence (lowerPowerMatrix)
open GeometricPrimeClippedRecurrence (clipped_moment_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_cross {m : ℕ} (σ : Fin n → PTm m) (h : Hinge) (x : PTm n) :
    Syn.subst σ (crossing h x) = crossing h (Syn.subst σ x) := by
  simp only [crossing,Search.mu,subst_ap2,subst_scalarAt]

/-- The first-row term plus the lower-moment term in a signed column. -/
def chargeAt (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) : PTm n :=
  let h := primeHinge grid horizon p
  let K := monus (scalarAt horizon x) (crossing h x)
  let g := primeGeometry positive grid horizon p
  let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
  let v := pointwiseProduct (indexPower g) (weightBody g)
  let low := ap2 (sumF (pB (lowerPowerMatrix g))) (scalarAt grid.order x) (pairT K x)
  scalarAt g.numeratorBase x*low+A*inst2 v zero x

private theorem subst_charge {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (grid : Grid)
    (horizon p : PTm 1) (x : PTm n) :
    Syn.subst σ (chargeAt positive grid horizon p x) = chargeAt positive grid horizon p (Syn.subst σ x) := by
  simp only [chargeAt,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_monus,PTm.subst_zero,
    subst_ap2,subst_pairT,subst_inst2,subst_scalarAt,subst_cross]

/-- The charge of an integer row vanishes when its search reaches the
sentinel horizon. The original arithmetic coefficient stays unchanged. -/
def maskedChargeAt (positive : Bool) (grid : Grid) (horizon : PTm 1) (p x : PTm n) : PTm n :=
  let y := pairT p x
  let h := packedPrimeHinge grid horizon
  let mask := monus one (eqb (crossing h y) (scalarAt h.horizon y))
  mask*chargeAt positive (packedGrid grid) h.horizon (fstT (var 0)) y

/-- The masked row multiplied by its original arithmetic coefficient. -/
def weightedChargeAt (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) : PTm n :=
  inst2 (arithmeticCoefficient data) p x*maskedChargeAt positive grid horizon p x

def weightedChargeBody (positive : Bool) (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : PTm 2 :=
  weightedChargeAt positive grid horizon data (var 0) (var 1)

private theorem weighted_charge_at (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) :
    inst2 (weightedChargeBody positive grid horizon data) p x = weightedChargeAt positive grid horizon data p x := by
  change Syn.subst ![p,x] (weightedChargeAt positive grid horizon data (var 0) (var 1)) = _
  simp only [weightedChargeAt,maskedChargeAt,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    subst_inst2,subst_charge,subst_eqb,subst_cross,subst_scalarAt,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The gap in the nominal positive or negative geometric rate. Its
base data are shared by all integer columns. -/
def gapAt (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) : PTm n :=
  let h := primeHinge grid horizon p
  let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
  monus A (scalarAt (primeGeometry positive grid horizon p).numeratorBase x)

private theorem subst_gap {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (grid : Grid)
    (horizon p : PTm 1) (x : PTm n) :
    Syn.subst σ (gapAt positive grid horizon p x) = gapAt positive grid horizon p (Syn.subst σ x) := by
  simp only [gapAt,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,subst_scalarAt]

/-- The common terminal error after the recurrence is multiplied by
the denominator base. -/
def terminalAt (grid : Grid) (horizon p : PTm 1) (x : PTm n) : PTm n :=
  let h := primeHinge grid horizon p
  let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
  A*(num 9*pw A (scalarAt horizon x))

private theorem subst_terminal {m : ℕ} (σ : Fin n → PTm m) (grid : Grid)
    (horizon p : PTm 1) (x : PTm n) :
    Syn.subst σ (terminalAt grid horizon p x) = terminalAt grid horizon p (Syn.subst σ x) := by
  simp only [terminalAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,subst_ap2,subst_scalarAt]

private theorem scalar_congr (f : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt f x ≐ scalarAt f y :=
  Prf.eqCongr f (fun _ => h)

private theorem large_at (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    scalarAt (primeHinge grid horizon p).largeBase x =
      pw (succ (scalarAt grid.denominator x)) (pw (scalarAt grid.scale x) (num 3)) := by
  simp only [primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ]

private theorem small_at (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    scalarAt (primeHinge grid horizon p).smallBase x =
      pw (scalarAt grid.denominator x) (pw (scalarAt grid.scale x) (num 3)) := by
  simp only [primeHinge,scalarAt,subst_ap2,PTm.subst_num]

private theorem rate_at (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    scalarAt (primeGeometry positive grid horizon p).numeratorBase x =
      scalarAt grid.denominator x*
        pw (if positive then succ (scalarAt grid.denominator x) else scalarAt grid.denominator x)
          (pw (scalarAt grid.scale x) (num 3)) := by
  cases positive <;> simp [primeGeometry,primeHinge,scalarAt,subst_ap2]

private theorem base_readback (grid : Grid) (p x : PTm n) :
    let z := pairT p x
    Γ ⊢[PRAAx] (scalarAt (packedGrid grid).denominator z ≐ scalarAt grid.denominator x) ⋏
      (scalarAt (packedGrid grid).scale z ≐ scalarAt grid.scale x) :=
  .andI (packed_denominator_at grid _ ▸ scalar_congr grid.denominator (snd_pair _ _))
    (packed_scale_at grid _ ▸ scalar_congr grid.scale (snd_pair _ _))

private theorem gap_readback (positive : Bool) (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    let h := packedPrimeHinge grid horizon
    let z := pairT i x
    Γ ⊢[PRAAx] gapAt positive (packedGrid grid) h.horizon (fstT (var 0)) z ≐
      gapAt positive grid horizon zero x := by
  intro h z
  have b := base_readback (Γ := Γ) grid i x
  have scale := congrAp2 powF (.eqRefl (num 3)) b.andE₂
  dsimp only [gapAt]
  rw [large_at,large_at,rate_at,rate_at]
  refine congrMonus (congrMul (congrSucc b.andE₁) (congrAp2 powF scale (congrSucc b.andE₁))) ?_
  cases positive
  · exact congrMul b.andE₁ (congrAp2 powF scale b.andE₁)
  · exact congrMul b.andE₁ (congrAp2 powF scale (congrSucc b.andE₁))

private theorem horizon_readback (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (packedPrimeHinge grid horizon).horizon (pairT i x) ≐ scalarAt horizon x := by
  rw [packed_horizon_at]
  exact scalar_congr horizon (snd_pair _ _)

private theorem terminal_readback (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] terminalAt (packedGrid grid) (packedPrimeHinge grid horizon).horizon (fstT (var 0)) (pairT i x) ≐
      terminalAt grid horizon zero x := by
  have b := base_readback (Γ := Γ) grid i x
  have e := congrAp2 powF (.eqRefl (num 3)) b.andE₂
  have a := congrMul (congrSucc b.andE₁) (congrAp2 powF e (congrSucc b.andE₁))
  dsimp only [terminalAt]
  rw [large_at,large_at]
  exact congrMul a (congrMul (.eqRefl _) (congrAp2 powF (horizon_readback _ _ _ _) a))

private theorem packed_budget (grid : Grid) (horizon : PTm 1) (i x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt grid.order x))*
      pw (succ (scalarAt grid.denominator x)) (succ (succ (scalarAt grid.order x))))) (scalarAt horizon x)) :
    let h := packedPrimeHinge grid horizon
    let z := pairT i x
    Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt (packedGrid grid).order z))*
      pw (succ (scalarAt (packedGrid grid).denominator z)) (succ (succ (scalarAt (packedGrid grid).order z)))))
      (scalarAt h.horizon z) := by
  intro h z
  have k : Γ ⊢[PRAAx] scalarAt (packedGrid grid).order z ≐ scalarAt grid.order x := by
    rw [packed_order_at]
    exact scalar_congr grid.order (snd_pair _ _)
  have s := (base_readback (Γ := Γ) grid i x).andE₁
  have lhs := congrMul (.eqRefl P)
    (congrMul (congrAp2 factF (congrSucc k) (.eqRefl zero))
      (congrAp2 powF (congrSucc (congrSucc k)) (congrSucc s)))
  exact le_congr lhs.eqSymm (horizon_readback (Γ := Γ) grid horizon i x).eqSymm budget

private theorem inactive_mass (grid : Grid) (horizon : PTm 1) (i x : PTm n)
    (inactive : Γ ⊢[PRAAx] le (scalarAt (packedPrimeHinge grid horizon).horizon (pairT i x))
      (crossing (packedPrimeHinge grid horizon) (pairT i x))) :
    Γ ⊢[PRAAx] inst2 (integerMassBody grid horizon) i x ≐ zero := by
  let h := packedPrimeHinge grid horizon
  let z := pairT i x
  let N := scalarAt h.horizon z
  let j := crossing h z
  let K := monus N j
  have bases : Γ ⊢[PRAAx] le (scalarAt h.smallBase z) (scalarAt h.largeBase z) := by
    change Γ ⊢[PRAAx] le (scalarAt (primeHinge (packedGrid grid) h.horizon (fstT (var 0))).smallBase z)
      (scalarAt (primeHinge (packedGrid grid) h.horizon (fstT (var 0))).largeBase z)
    rw [small_at,large_at]
    exact pw_le_pw _ (le_succ_self _)
  have empty (f : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF f) K (pairT j z) ≐ zero :=
    (congrAp2 (sumF f) inactive (.eqRefl _)).eqTrans (sum_zero _ _)
  have split := sum_hinge_split (Γ := Γ) h z bases
  have noMass : Γ ⊢[PRAAx] ap2 (sumF (hingeBody h)) N z ≐ zero :=
    (add_zero _).eqSymm.eqTrans ((congrAdd (.eqRefl _) (empty (offB (negativeBody h)))).eqSymm.eqTrans
      (split.eqTrans (empty (offB (positiveBody h)))))
  rw [integer_mass_at]
  exact (congrAp2 (sumF (hingeBody h)) (horizon_readback grid horizon i x).eqSymm (.eqRefl _)).eqTrans noMass

private theorem row_bound (grid : Grid) (horizon : PTm 1) (i x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt grid.order x))*
      pw (succ (scalarAt grid.denominator x)) (succ (succ (scalarAt grid.order x))))) (scalarAt horizon x)) :
    let g (s : Bool) := gapAt s grid horizon zero x
    let c (s : Bool) := maskedChargeAt s grid horizon i x
    let T := terminalAt grid horizon zero x
    let mass := inst2 (integerMassBody grid horizon) i x
    let L := P*(g true*g false*mass+g true*c false)
    let R := P*(g false*c true)
    Γ ⊢[PRAAx] le L (R+g true*T) ⋏ le R (L+g false*T) := by
  intro g c T mass L R
  let h := packedPrimeHinge grid horizon
  let z := pairT i x
  let N := scalarAt h.horizon z
  let j := crossing h z
  refine .orE (lt_or_le j N) ?_ ?_
  · let Δ := lt j N :: Γ
    let G := packedGrid grid
    let p : PTm 1 := fstT (var 0)
    let A (s : Bool) := gapAt s G h.horizon p z
    let charge (s : Bool) := chargeAt s G h.horizon p z
    let m := ap2 (sumF (hingeBody h)) N z
    let d := terminalAt G h.horizon p z
    have actual : Δ ⊢[PRAAx]
        le (P*(A true*A false*m+A true*charge false)) (P*(A false*charge true)+A true*d) ⋏
        le (P*(A false*charge true)) (P*(A true*A false*m+A true*charge false)+A false*d) :=
      clipped_moment_bound G h.horizon p z P Prf.hyp0 (packed_budget grid horizon i x P budget).wk
    have bit : Δ ⊢[PRAAx] monus one (eqb j N) ≐ one :=
      Common.eqb_compl_one_of_ne (Common.ne_of_lt Prf.hyp0)
    have cEq (s : Bool) : Δ ⊢[PRAAx] charge s ≐ c s :=
      ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)).eqSymm
    have gEq (s : Bool) : Δ ⊢[PRAAx] A s ≐ g s := gap_readback s grid horizon i x
    have dEq : Δ ⊢[PRAAx] d ≐ T := terminal_readback grid horizon i x
    have mEq : Δ ⊢[PRAAx] m ≐ mass := by
      rw [show mass = inst2 (integerMassBody grid horizon) i x from rfl,integer_mass_at]
      exact congrAp2 _ (horizon_readback grid horizon i x) (.eqRefl _)
    have lEq : Δ ⊢[PRAAx] P*(A true*A false*m+A true*charge false) ≐ L :=
      congrMul (.eqRefl _) (congrAdd (congrMul (congrMul (gEq true) (gEq false)) mEq)
        (congrMul (gEq true) (cEq false)))
    have rEq : Δ ⊢[PRAAx] P*(A false*charge true) ≐ R :=
      congrMul (.eqRefl _) (congrMul (gEq false) (cEq true))
    exact .andI (le_congr lEq (congrAdd rEq (congrMul (gEq true) dEq)) actual.andE₁)
      (le_congr rEq (congrAdd lEq (congrMul (gEq false) dEq)) actual.andE₂)
  · let Δ := le N j :: Γ
    have eq : Δ ⊢[PRAAx] j ≐ N := le_antisymm (crossing_le h z).wk Prf.hyp0
    have bit := Common.eqb_compl_zero_of_eq eq
    have zeroCharge (s : Bool) : Δ ⊢[PRAAx] c s ≐ zero :=
      (congrMul bit (.eqRefl _)).eqTrans (zero_mul _)
    have mEq : Δ ⊢[PRAAx] mass ≐ zero := inactive_mass grid horizon i x Prf.hyp0
    have lEq : Δ ⊢[PRAAx] L ≐ zero :=
      (congrMul (.eqRefl _) (congrAdd ((congrMul (.eqRefl _) mEq).eqTrans (mul_zero _))
        ((congrMul (.eqRefl _) (zeroCharge false)).eqTrans (mul_zero _)))).eqTrans
        ((congrMul (.eqRefl _) (zero_add _)).eqTrans (mul_zero _))
    have rEq : Δ ⊢[PRAAx] R ≐ zero :=
      (congrMul (.eqRefl _) ((congrMul (.eqRefl _) (zeroCharge true)).eqTrans (mul_zero _))).eqTrans (mul_zero _)
    exact .andI (le_congr lEq.eqSymm (.eqRefl _) (zero_le _))
      (le_congr rEq.eqSymm (.eqRefl _) (zero_le _))

private theorem weighted_row (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt grid.order x))*
      pw (succ (scalarAt grid.denominator x)) (succ (succ (scalarAt grid.order x))))) (scalarAt horizon x)) :
    let g (s : Bool) := gapAt s grid horizon zero x
    let c (s : Bool) := inst2 (weightedChargeBody s grid horizon data) i x
    let T := terminalAt grid horizon zero x
    let mass := inst2 (weightedIntegerMassBody grid horizon data) i x
    let coeff := inst2 (arithmeticCoefficient data) i x
    let L := (P*g true*g false)*mass+(P*g true)*c false
    let R := (P*g false)*c true
    Γ ⊢[PRAAx] le L (R+(g true*T)*coeff) ⋏ le R (L+(g false*T)*coeff) := by
  intro g c T mass coeff L R
  have row := row_bound grid horizon i x P budget
  have scaleUp := mul_le_mul_right coeff row.andE₁
  have scaleDown := mul_le_mul_right coeff row.andE₂
  have left : Γ ⊢[PRAAx]
      (P*(g true*g false*inst2 (integerMassBody grid horizon) i x+
        g true*maskedChargeAt false grid horizon i x))*coeff ≐ L := by
    dsimp only [L,mass,c]
    rw [weighted_integer_mass_at,weighted_charge_at]
    dsimp only [weightedChargeAt,coeff]
    ipra_ring
  have right : Γ ⊢[PRAAx] (P*(g false*maskedChargeAt true grid horizon i x))*coeff ≐ R := by
    dsimp only [R,c]
    rw [weighted_charge_at]
    dsimp only [weightedChargeAt,coeff]
    ipra_ring
  exact .andI (le_congr left ((add_mul _ _ _).eqTrans (congrAdd right (.eqRefl _))) scaleUp)
    (le_congr right ((add_mul _ _ _).eqTrans (congrAdd left (.eqRefl _))) scaleDown)

private def leftBody (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : PTm 2 :=
  let g (s : Bool) : PTm 2 := gapAt s grid horizon zero (var 1)
  (g true*g false)*weightedIntegerMassBody grid horizon data+
    g true*weightedChargeBody false grid horizon data

private def rightBody (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : PTm 2 :=
  gapAt false grid horizon zero (var 1)*weightedChargeBody true grid horizon data

private theorem left_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    let g (s : Bool) := gapAt s grid horizon zero x
    inst2 (leftBody grid horizon data) i x =
      (g true*g false)*inst2 (weightedIntegerMassBody grid horizon data) i x+
        g true*inst2 (weightedChargeBody false grid horizon data) i x := by
  simp only [leftBody,inst2,PTm.subst_add,PTm.subst_mul,subst_gap,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem right_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    inst2 (rightBody grid horizon data) i x =
      gapAt false grid horizon zero x*inst2 (weightedChargeBody true grid horizon data) i x := by
  simp only [rightBody,inst2,PTm.subst_mul,subst_gap,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem sums_bound (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (K x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt grid.order x))*
      pw (succ (scalarAt grid.denominator x)) (succ (succ (scalarAt grid.order x))))) (scalarAt horizon x)) :
    let g (s : Bool) := gapAt s grid horizon zero x
    let T := terminalAt grid horizon zero x
    let L := ap2 (sumF (leftBody grid horizon data)) K x
    let R := ap2 (sumF (rightBody grid horizon data)) K x
    let S := ap2 (sumF (arithmeticCoefficient data)) K x
    Γ ⊢[PRAAx] le (P*L) (P*R+(g true*T)*S) ⋏ le (P*R) (P*L+(g false*T)*S) := by
  intro g T L R S
  let f := leftBody grid horizon data
  let h := rightBody grid horizon data
  let q := arithmeticCoefficient data
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      (le (Syn.shift P*inst2 f (var 0) (Syn.shift x))
        (Syn.shift P*inst2 h (var 0) (Syn.shift x)+Syn.shift (g true*T)*inst2 q (var 0) (Syn.shift x)) ⋏
       le (Syn.shift P*inst2 h (var 0) (Syn.shift x))
        (Syn.shift P*inst2 f (var 0) (Syn.shift x)+Syn.shift (g false*T)*inst2 q (var 0) (Syn.shift x)))) := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let Δ := lt i (Syn.shift K) :: Γ.map Fm.shift
    have clock : Δ ⊢[PRAAx] le (Syn.shift P*(fact (succ (scalarAt grid.order z))*
        pw (succ (scalarAt grid.denominator z)) (succ (succ (scalarAt grid.order z))))) (scalarAt horizon z) := by
      simpa only [z,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_ap2,subst_scalarAt] using
        (Order.shift_le budget).wk
    have rate (s : Bool) : Syn.shift (g s*T) =
        gapAt s grid horizon zero z*terminalAt grid horizon zero z := by
      simp only [g,T,z,Syn.shift,PTm.subst_mul,subst_gap,subst_terminal]
    rw [rate true,rate false,show f = leftBody grid horizon data from rfl,
      show h = rightBody grid horizon data from rfl,left_at,right_at]
    have e := weighted_row (Γ := Δ) grid horizon data i z (Syn.shift P) clock
    exact .andI (le_congr (by ipra_ring) (by ipra_ring) e.andE₁)
      (le_congr (by ipra_ring) (by ipra_ring) e.andE₂)
  exact .andI (sum_scaled_le_weighted_pair f h q P P (g true*T) x x x K
      (.allI (.impI ((rows.allOpen.wk.impE Prf.hyp0).andE₁))))
    (sum_scaled_le_weighted_pair h f q P P (g false*T) x x x K
      (.allI (.impI ((rows.allOpen.wk.impE Prf.hyp0).andE₂))))

private theorem scale_body_sum (a : PTm 1) (f : PTm 2) (K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scalarAt a (var 1)*f)) K x ≐ scalarAt a x*ap2 (sumF f) K x := by
  refine sum_scale_bounded (scalarAt a (var 1)*f) f K _ x x (.allI (.impI ?_))
  simp only [inst2,PTm.subst_mul,subst_scalarAt,Syn.shift,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

private theorem read_gap (s : Bool) (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    scalarAt (gapAt s grid horizon zero (var 0)) x = gapAt s grid horizon zero x := by
  simp only [scalarAt,subst_gap,Syn.subst_var]

private theorem left_sum (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let K := succ (scalarAt data.cutoff x)
    let H := primeRemainderHinge grid horizon data
    let g (s : Bool) := gapAt s grid horizon zero x
    Γ ⊢[PRAAx] ap2 (sumF (leftBody grid horizon data)) K x ≐
      g true*g false*momentNumerator H (scalarAt horizon x) K x+
        g true*ap2 (sumF (weightedChargeBody false grid horizon data)) K x := by
  intro K H g
  let a (s : Bool) : PTm 1 := gapAt s grid horizon zero (var 0)
  let f := weightedIntegerMassBody grid horizon data
  let z := weightedChargeBody false grid horizon data
  have shape : leftBody grid horizon data = LeanProofs.IPRA.addBody
      (scalarAt (a true*a false) (var 1)*f) (scalarAt (a true) (var 1)*z) := by
    simp only [leftBody,LeanProofs.IPRA.addBody,scalarAt,PTm.subst_mul,subst_gap,Syn.subst_var,a,f,z]
  rw [shape]
  refine (LeanProofs.IPRA.sum_add _ _ K x).eqTrans (congrAdd ?_ ?_)
  · have scaled := scale_body_sum (Γ := Γ) (a true*a false) f K x
    have factored := prime_remainder_weighted_integer_mass (Γ := Γ) grid horizon data x
    have eq : scalarAt (a true*a false) x = g true*g false := by
      simp only [a,g,scalarAt,PTm.subst_mul,subst_gap,Syn.subst_var]
    rw [eq] at scaled
    exact scaled.eqTrans (congrMul (.eqRefl _) factored.eqSymm)
  · simpa only [a,g,read_gap] using (scale_body_sum (Γ := Γ) (a true) z K x)

private theorem right_sum (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (rightBody grid horizon data)) K x ≐
      gapAt false grid horizon zero x*ap2 (sumF (weightedChargeBody true grid horizon data)) K x := by
  let a : PTm 1 := gapAt false grid horizon zero (var 0)
  have shape : rightBody grid horizon data = scalarAt a (var 1)*weightedChargeBody true grid horizon data := by
    simp only [rightBody,a,read_gap]
  rw [shape]
  simpa only [a,read_gap] using scale_body_sum (Γ := Γ) a (weightedChargeBody true grid horizon data) K x

/-- Bound the entire original weighted geometric moment by the two
entry and lower-moment columns. The terminal error carries the proved
harmonic bound for the coefficient mass, including the original
factorial scales. -/
theorem prime_remainder_weighted_recurrence
    (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x P : PTm n)
    (budget : Γ ⊢[PRAAx] le (P*(fact (succ (scalarAt grid.order x))*
      pw (succ (scalarAt grid.denominator x)) (succ (succ (scalarAt grid.order x))))) (scalarAt horizon x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x)) :
    let N := scalarAt horizon x
    let K := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    let g (s : Bool) := gapAt s grid horizon zero x
    let H := primeRemainderHinge grid horizon data
    let c (s : Bool) := ap2 (sumF (weightedChargeBody s grid horizon data)) (succ K) x
    let L := g true*g false*momentNumerator H N (succ K) x+g true*c false
    let R := g false*c true
    let T := terminalAt grid horizon zero x
    let C := two*fact K*(PrimeRemainderHarmonicBound.logNum M F K+num 4*F)
    Γ ⊢[PRAAx] le (P*L) (P*R+(g true*T)*C) ⋏ le (P*R) (P*L+(g false*T)*C) := by
  intro N K M F g H c L R T C
  let S := ap2 (sumF (arithmeticCoefficient data)) (succ K) x
  have e := sums_bound grid horizon data (succ K) x P budget
  have m : Γ ⊢[PRAAx] le S C :=
    GeometricPrimeCoefficientMass.coefficient_mass_bound data x hN hM hL hCheb
  have eqL := congrMul (.eqRefl P) (left_sum (Γ := Γ) grid horizon data x)
  have eqR := congrMul (.eqRefl P) (right_sum (Γ := Γ) grid horizon data (succ K) x)
  exact .andI
    (le_trans (le_congr eqL (congrAdd eqR (.eqRefl _)) e.andE₁)
      (add_le_add_left _ (mul_le_mul_left _ m)))
    (le_trans (le_congr eqR (congrAdd eqL (.eqRefl _)) e.andE₂)
      (add_le_add_left _ (mul_le_mul_left _ m)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeWeightedRecurrence
