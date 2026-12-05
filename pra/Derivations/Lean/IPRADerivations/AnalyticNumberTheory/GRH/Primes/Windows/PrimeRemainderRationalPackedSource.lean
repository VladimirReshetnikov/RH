import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModelGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPhysicalRatioPrograms

/-! Let the exact scalar numerator and denominator programs read a
mesh index from the first field of the input while the original prime
and centered source data continue to use the second field. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedSource

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data common hData)
open CenteredGeometricPrimeSource (primeBody sourcePos sourceNeg source_pos_at source_neg_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderGeometricHinge
  (arithmeticCoefficient hingeBody hingeMatrix lastCutoff packed_denominator_at packed_horizon_at packed_scale_at
    packedGrid packedPrimeHinge primeHinge primeRemainderHinge)
open PrimeRemainderRationalHinge (originalHinge unweighted_row_at)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderObservedEntryFold (Observation)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index : PTm 1 := fstT (var 0)

def liftScalar (f : PTm 1) : PTm 1 := Syn.subst (fun _ => sndT (var 0)) f

def liftRow (f : PTm 2) : PTm 2 := Syn.subst ![var 0,sndT (var 1)] f

def liftGrid (grid : Grid) : Grid :=
  ⟨liftScalar grid.scale, liftScalar grid.denominator, liftScalar grid.order, liftScalar grid.growth,
    liftScalar grid.tolerance, liftScalar grid.multiplier, liftScalar grid.place, liftRow grid.weight,
    liftRow grid.fpos, liftRow grid.fneg, liftRow grid.gpos, liftRow grid.gneg⟩

def liftArithmetic (data : SmoothingData) : SmoothingData :=
  ⟨liftScalar data.twist, liftScalar data.modulus, liftScalar data.cutoff, liftScalar data.mesh,
    liftScalar data.horizon⟩

def liftObservation (o : Observation) : Observation :=
  ⟨liftGrid o.grid,liftScalar o.length,liftScalar o.weightClock,liftScalar o.tolerance,
    liftScalar o.logarithmClock,liftScalar o.logarithmHorizon,liftScalar o.logRadius,liftScalar o.order⟩

def liftSource (data : Data) : Data :=
  ⟨liftGrid data.grid,liftScalar data.horizon,liftArithmetic data.arithmetic,liftScalar data.logSlope,
    liftScalar data.centerPos,liftScalar data.centerNeg⟩

theorem scalar_lift_at (f : PTm 1) (y : PTm n) :
    scalarAt (liftScalar f) y = scalarAt f (sndT y) := by
  simp only [liftScalar,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]

theorem index_at (j x : PTm n) :
    Γ ⊢[PRAAx] scalarAt index (pairT j x) ≐ j := by
  simpa only [index,scalarAt,subst_fstT,Syn.subst_var] using (fst_pair (Γ := Γ) j x)

theorem lifted_scalar_at (f : PTm 1) (j x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (liftScalar f) (pairT j x) ≐ scalarAt f x := by
  rw [scalar_lift_at]
  exact Prf.eqCongr f (fun _ => snd_pair j x)

private theorem row_lift_at (f : PTm 2) (i y : PTm n) :
    inst2 (liftRow f) i y = inst2 f i (sndT y) := by
  simp only [liftRow,inst2,Syn.subst_subst]
  congr 1
  funext t
  fin_cases t <;> simp

theorem lifted_row_at (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftRow f) i (pairT j x) ≐ inst2 f i x := by
  rw [row_lift_at]
  exact congrInst2 f (.eqRefl i) (snd_pair j x)

theorem lifted_last_cutoff (grid : Grid) (horizon : PTm 1) :
    lastCutoff (liftGrid grid) (liftScalar horizon) = liftScalar (lastCutoff grid horizon) := by
  simp only [lastCutoff,primeHinge,liftGrid,liftScalar,quo,pw,subst_ap2,PTm.subst_succ,PTm.subst_num]

theorem lifted_hData (data : Data) : hData (liftSource data) = liftArithmetic (hData data) := by
  unfold liftSource hData liftArithmetic
  rw [lifted_last_cutoff]

theorem lifted_common_at (data : Data) (y : PTm n) :
    common (liftSource data) y = common data (sndT y) := by
  have scalarPow (f g : PTm 1) (x : PTm n) :
      scalarAt (pw f g) x = pw (scalarAt f x) (scalarAt g x) := by
    simp only [scalarAt,pw,subst_ap2]
  have scalarSucc (f : PTm 1) (x : PTm n) :
      scalarAt (succ f) x = succ (scalarAt f x) := by rfl
  have scalarThree (x : PTm n) : scalarAt (num 3) x = num 3 := by
    simp only [scalarAt,PTm.subst_num]
  change fact (scalarAt (lastCutoff (liftGrid data.grid) (liftScalar data.horizon)) y)*
      pw (scalarAt (pw (succ (liftScalar data.grid.denominator)) (pw (liftScalar data.grid.scale) (num 3))) y)
        (scalarAt (liftScalar data.horizon) y) =
    fact (scalarAt (lastCutoff data.grid data.horizon) (sndT y))*
      pw (scalarAt (pw (succ data.grid.denominator) (pw data.grid.scale (num 3))) (sndT y))
        (scalarAt data.horizon (sndT y))
  simp only [lifted_last_cutoff,scalarPow,scalarSucc,scalarThree,scalar_lift_at]

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem coefficient_at (data : SmoothingData) (x t : PTm n) :
    let d := scalarAt data.twist x
    let q := scalarAt data.modulus x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    let H := fact (scalarAt data.cutoff x)
    inst2 (arithmeticCoefficient data) t x = twistedResidue d q t*Lam wt t (pairT M F)*quo H t := by
  change Syn.subst ![t,x] (arithmeticCoefficient data) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem lifted_arithmetic_at (data : SmoothingData) (i y : PTm n) :
    inst2 (arithmeticCoefficient (liftArithmetic data)) i y =
      inst2 (arithmeticCoefficient data) i (sndT y) := by
  rw [coefficient_at,coefficient_at]
  simp only [liftArithmetic,scalar_lift_at]

private theorem hinge_entry_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData)
    (i t x : PTm n) :
    let A := pw (scalarAt grid.scale x) (num 3)
    let S := scalarAt grid.denominator x
    let N := scalarAt horizon x
    let B := pw (succ S) A
    let D := pw S A
    Γ ⊢[PRAAx] inst2 (hingeBody (originalHinge grid horizon data)) i (pairT t x) ≐
      inst2 (arithmeticCoefficient data) t x*pw B (monus N i)*monus (pw B i) (t*pw D i) := by
  intro A S N B D
  let y := pairT t x
  let h := originalHinge grid horizon data
  have hWeight : inst2 h.weight i y = inst2 (arithmeticCoefficient data) (fstT y) (sndT y) := by
    change Syn.subst ![i,y] (inst2 (arithmeticCoefficient data) (fstT (var 1)) (sndT (var 1))) = _
    simp [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var]
  have hLarge : scalarAt h.largeBase y =
      pw (succ (scalarAt grid.denominator (sndT y))) (pw (scalarAt grid.scale (sndT y)) (num 3)) := by
    have read : scalarAt h.largeBase y =
        pw (succ (scalarAt (packedGrid grid).denominator y)) (pw (scalarAt (packedGrid grid).scale y) (num 3)) := by
      simp only [h,originalHinge,primeRemainderHinge,primeHinge,packedGrid,scalarAt,pw,
        PTm.subst_succ,PTm.subst_num,subst_ap2]
    rw [read,packed_denominator_at,packed_scale_at]
  have hSmall : scalarAt h.smallBase y =
      pw (scalarAt grid.denominator (sndT y)) (pw (scalarAt grid.scale (sndT y)) (num 3)) := by
    have read : scalarAt h.smallBase y =
        pw (scalarAt (packedGrid grid).denominator y) (pw (scalarAt (packedGrid grid).scale y) (num 3)) := by
      simp only [h,originalHinge,primeRemainderHinge,primeHinge,packedGrid,scalarAt,pw,
        PTm.subst_num,subst_ap2]
    rw [read,packed_denominator_at,packed_scale_at]
  have hHorizon : scalarAt h.horizon y = scalarAt horizon (sndT y) := packed_horizon_at grid horizon y
  have hPower : scalarAt h.primePower y = fstT y := by
    change scalarAt (fstT (var 0)) y = fstT y
    simp only [scalarAt,subst_fstT,Syn.subst_var]
  have lhs : inst2 (hingeBody h) i y = inst2 h.weight i y*pw (scalarAt h.largeBase y)
        (monus (scalarAt h.horizon y) i)*monus (pw (scalarAt h.largeBase y) i)
          (scalarAt h.primePower y*pw (scalarAt h.smallBase y) i) := by
    change Syn.subst ![i,y] ((h.weight*pw (scalarAt h.largeBase (var 1))
      (monus (scalarAt h.horizon (var 1)) (var 0)))*monus (pw (scalarAt h.largeBase (var 1)) (var 0))
      (scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))) = _
    simp only [inst2,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,subst_scalarAt,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [lhs,hWeight,hLarge,hSmall,hHorizon,hPower]
  have sc (p : PTm 1) : Γ ⊢[PRAAx] scalarAt p (sndT y) ≐ scalarAt p x :=
    Prf.eqCongr p (fun _ => snd_pair t x)
  have eA := congrAp2 powF (.eqRefl (num 3)) (sc grid.scale)
  have eB := congrAp2 powF eA (congrSucc (sc grid.denominator))
  have eD := congrAp2 powF eA (sc grid.denominator)
  have eT := fst_pair (Γ := Γ) t x
  exact congrMul (congrMul (congrInst2 _ eT (snd_pair t x))
      (congrAp2 powF (congrMonus (sc horizon) (.eqRefl i)) eB))
    (congrMonus (congrAp2 powF (.eqRefl i) eB)
      (congrMul eT (congrAp2 powF (.eqRefl i) eD)))

private theorem hinge_lift_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData)
    (i t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (hingeBody (originalHinge (liftGrid grid) (liftScalar horizon) (liftArithmetic data)))
        i (pairT t y) ≐
      inst2 (hingeBody (originalHinge grid horizon data)) i (pairT t (sndT y)) := by
  have left := hinge_entry_at (Γ := Γ) (liftGrid grid) (liftScalar horizon) (liftArithmetic data) i t y
  have right := hinge_entry_at (Γ := Γ) grid horizon data i t (sndT y)
  simp only [liftGrid,scalar_lift_at,lifted_arithmetic_at] at left
  exact left.eqTrans right.eqSymm

private theorem matrix_at (h : PrimeRemainderGeometricHinge.Hinge) (i t y : PTm n) :
    inst3 (hingeMatrix h) i t y = inst2 (hingeBody h) i (pairT t y) := by
  simp only [hingeMatrix,inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

/-- Lifting the source does not change any of its original clipped
prime rows. The index carried in the first input field is ignored. -/
theorem lifted_prime_body_at (data : Data) (i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeBody (liftSource data)) i y ≐ inst2 (primeBody data) i (sndT y) := by
  let G := originalHinge data.grid data.horizon (hData data)
  let H := originalHinge (liftGrid data.grid) (liftScalar data.horizon) (liftArithmetic (hData data))
  let K := succ (lastCutoff data.grid data.horizon)
  let X := scalarAt K (sndT y)
  let w := pairT i y
  let z := pairT i (sndT y)
  have eBound : scalarAt (succ (lastCutoff (liftGrid data.grid) (liftScalar data.horizon))) y = X := by
    rw [lifted_last_cutoff]
    simp only [X,K,scalarAt,PTm.subst_succ]
    exact congrArg succ (scalar_lift_at (lastCutoff data.grid data.horizon) y)
  have left : inst2 (primeBody (liftSource data)) i y =
      inst2 (oB (hingeMatrix H)) i (pairT X y) := by
    change inst2 (PrimeRemainderRationalHinge.unweightedRows
      (originalHinge (liftGrid data.grid) (liftScalar data.horizon) (hData (liftSource data)))
      (succ (lastCutoff (liftGrid data.grid) (liftScalar data.horizon)))) i y = _
    rw [lifted_hData,unweighted_row_at,eBound]
  have right : inst2 (primeBody data) i (sndT y) =
      inst2 (oB (hingeMatrix G)) i (pairT X (sndT y)) :=
    unweighted_row_at G K i (sndT y)
  rw [left,right]
  refine (oB_at (hingeMatrix H) i X y).eqTrans ((sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (oB_at (hingeMatrix G) i X (sndT y)).eqSymm)
  let t : PTm (n+1) := var 0
  let j := Syn.shift i
  let p := Syn.shift y
  let Δ := lt t (Syn.shift X) :: Γ.map Fm.shift
  have pair₁ : Syn.shift w = pairT j p := by simp only [w,j,p,Syn.shift,subst_pairT]
  have pair₂ : Syn.shift z = pairT j (sndT p) := by simp only [z,j,p,Syn.shift,subst_pairT,subst_sndT]
  rw [pair₁,pair₂,inst2_rowB,inst2_rowB]
  have exposed (h : PrimeRemainderGeometricHinge.Hinge) (p : PTm (n+1)) :
      Δ ⊢[PRAAx] inst3 (hingeMatrix h) (fstT (pairT j p)) t (sndT (pairT j p)) ≐
        inst2 (hingeBody h) j (pairT t p) := by
    rw [matrix_at]
    exact congrInst2 _ (fst_pair j p) (congrPairT (.eqRefl t) (snd_pair j p))
  exact (exposed H p).eqTrans ((hinge_lift_at data.grid data.horizon (hData data) j t p).eqTrans
    (exposed G (sndT p)).eqSymm)

theorem lifted_source_pos_at (data : Data) (i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourcePos (liftSource data)) i y ≐ inst2 (sourcePos data) i (sndT y) := by
  have left := source_pos_at (Γ := Γ) (liftSource data) i y
  have right := source_pos_at (Γ := Γ) data i (sndT y)
  let p := liftSource data
  let x := sndT y
  change Γ ⊢[PRAAx] inst2 (sourcePos p) i y ≐
    phi (scalarAt p.arithmetic.modulus y)*inst2 (primeBody p) i y+
      common p y*phi (scalarAt p.arithmetic.modulus y)*scalarAt p.centerNeg y at left
  change Γ ⊢[PRAAx] inst2 (sourcePos data) i x ≐
    phi (scalarAt data.arithmetic.modulus x)*inst2 (primeBody data) i x+
      common data x*phi (scalarAt data.arithmetic.modulus x)*scalarAt data.centerNeg x at right
  rw [show common p y = common data x from lifted_common_at data y] at left
  simp only [p,liftSource,liftArithmetic,scalar_lift_at] at left
  exact left.eqTrans ((congrAdd (congrMul (.eqRefl _) (lifted_prime_body_at data i y)) (.eqRefl _)).eqTrans right.eqSymm)

theorem lifted_source_neg_at (data : Data) (i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourceNeg (liftSource data)) i y ≐ inst2 (sourceNeg data) i (sndT y) := by
  have left := source_neg_at (Γ := Γ) (liftSource data) i y
  have right := source_neg_at (Γ := Γ) data i (sndT y)
  let p := liftSource data
  let x := sndT y
  change Γ ⊢[PRAAx] inst2 (sourceNeg p) i y ≐ common p y*
    (scalarAt p.logSlope y*i+phi (scalarAt p.arithmetic.modulus y)*scalarAt p.centerPos y) at left
  change Γ ⊢[PRAAx] inst2 (sourceNeg data) i x ≐ common data x*
    (scalarAt data.logSlope x*i+phi (scalarAt data.arithmetic.modulus x)*scalarAt data.centerPos x) at right
  rw [show common p y = common data x from lifted_common_at data y] at left
  simp only [p,liftSource,liftArithmetic,scalar_lift_at] at left
  exact left.eqTrans right.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPackedSource
