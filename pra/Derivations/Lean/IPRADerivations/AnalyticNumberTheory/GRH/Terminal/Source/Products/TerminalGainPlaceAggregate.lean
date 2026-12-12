import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalGainTranspose

/-! The class-one and full-unit gain columns both use the original
dense source place sum. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceAggregate

open_ipra
open TerminalOriginalPrimeExponent (SourceData)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum
  (aBody totalBody a_body_at total_body_at data subst_data localSum subst_localSum unitMask classOneMask)
open TerminalOriginalGainTranspose (aParameters totalParameters a_at total_at aData gainData)
open TerminalGainPlaceColumn (value subst_value weights subst_weights as_dense)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight place_weight_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first family uses the a-place order. The second family uses
the weight at the source place itself. -/
def orderAt (classOne : Bool) (s : SourceData) (τ y : PTm n) :=
  let x := scalarAt s.near y
  let N := scalarAt s.far y
  let b := scalarAt s.base y
  if classOne then x*b else placeWeight (selected (scalarAt s.places y) τ) x N b

def placeMask (classOne : Bool) (s : SourceData) (τ y : PTm n) :=
  let unit := unitMask (scalarAt s.conductor y) τ
  if classOne then unit*classOneMask (scalarAt s.modulus y) τ else unit

def body (classOne : Bool) : PTm 2 := if classOne then aBody else totalBody

def parameterBody (classOne : Bool) (s : SourceData) : PTm 2 :=
  if classOne then aParameters s else totalParameters s

private theorem subst_orderAt {m : ℕ} (σ : Fin n → PTm m) (a : Bool) (s : SourceData) (τ y : PTm n) :
    Syn.subst σ (orderAt a s τ y) = orderAt a s (Syn.subst σ τ) (Syn.subst σ y) := by
  cases a <;> simp only [orderAt,Bool.false_eq_true,if_false,if_true,PTm.subst_mul,
    subst_scalarAt,subst_placeWeight,TerminalOriginalPrimeGainSum.subst_selected]

private theorem subst_unitMask {m : ℕ} (σ : Fin n → PTm m) (Q τ : PTm n) :
    Syn.subst σ (unitMask Q τ) = unitMask (Syn.subst σ Q) (Syn.subst σ τ) := by
  simp only [unitMask,subst_eqb,gcd,subst_ex2,PTm.subst_succ,PTm.subst_zero,one]

private theorem subst_placeMask {m : ℕ} (σ : Fin n → PTm m) (a : Bool) (s : SourceData) (τ y : PTm n) :
    Syn.subst σ (placeMask a s τ y) = placeMask a s (Syn.subst σ τ) (Syn.subst σ y) := by
  cases a <;> simp only [placeMask,Bool.false_eq_true,if_false,if_true,PTm.subst_mul,
    subst_unitMask,TerminalOriginalPrimeGainSum.subst_classOneMask,subst_scalarAt]

private theorem order_le (a : Bool) (s : SourceData) (τ y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    Γ ⊢[PRAAx] le (orderAt a s τ y) (scalarAt s.near y*scalarAt s.base y) := by
  cases a
  · have h := place_weight_bounds (selected (scalarAt s.places y) τ) _ _ _ _ hQ hx hN hb div
    exact le_trans h.andE₂.andE₂.andE₁
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (scalarAt s.base y) hx))
  · exact le_refl _

private theorem row (a : Bool) (s : SourceData) (p τ y : PTm n) :
    let N := scalarAt s.far y
    let Y := orderAt a s τ y
    let C := placeMask a s τ y
    let data := gainData s p y
    Γ ⊢[PRAAx] inst2 (body a) τ (inst2 (parameterBody a s) p y) ≐ C*localSum N data Y τ := by
  cases a
  · simp only [body,parameterBody,if_false,Bool.false_eq_true,total_at]
    exact total_body_at _ _ _ _ _ _ _ _
  · simp only [body,parameterBody,if_true,a_at]
    exact a_body_at _ _ _ _ _ _ _ _ _

/-- The literal original place column agrees with the dense prime
sum at the corresponding original order and source filter. -/
theorem column (a : Bool) (s : SourceData) (w h : PTm 2) (τ y z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt s.twist y))
    (odd : Γ ⊢[PRAAx] par (scalarAt s.twist y) ≐ one)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (logs : Γ ⊢[PRAAx] weights w h (scalarAt s.far y) y z) :
    let N := scalarAt s.far y
    let C := placeMask a s τ y
    let Y := orderAt a s τ y
    Γ ⊢[PRAAx] inst2 (pB (TerminalPrimeGainTranspose.matrix (body a) (parameterBody a s) w)) τ (pairT N y) ≐
      C*value h (scalarAt s.twist y) (scalarAt s.conductor y) (scalarAt s.places y)
        (scalarAt s.near y) N (scalarAt s.base y) Y τ z := by
  intro N C Y
  refine as_dense (body a) (parameterBody a s) w h C _ _ _ _ N _ Y τ y z hd odd hQ hx hN hb div
    (order_le a s τ y hQ hx hN hb div) logs ?_
  ipra_enter [_inside] using [N,C,Y,subst_scalarAt,subst_placeMask,subst_orderAt]
  exact row a s (var 0) (Syn.shift τ) (Syn.shift y)

def placeValue (a : Bool) (s : SourceData) (h : PTm 2) (τ y z : PTm n) :=
  placeMask a s τ y*value h (scalarAt s.twist y) (scalarAt s.conductor y) (scalarAt s.places y)
    (scalarAt s.near y) (scalarAt s.far y) (scalarAt s.base y) (orderAt a s τ y) τ z

private theorem subst_placeValue {m : ℕ} (σ : Fin n → PTm m) (a : Bool) (s : SourceData) (h : PTm 2)
    (τ y z : PTm n) :
    Syn.subst σ (placeValue a s h τ y z) = placeValue a s h (Syn.subst σ τ) (Syn.subst σ y) (Syn.subst σ z) := by
  simp only [placeValue,PTm.subst_mul,subst_placeMask,subst_value,subst_orderAt,subst_scalarAt]

/-- Each row computes the original dense Mangoldt sum at its place
and applies the original class and unit filters. -/
def densePlaceBody (a : Bool) (s : SourceData) (h : PTm 2) : PTm 2 :=
  placeValue a s h (var 0) (fstT (var 1)) (sndT (var 1))

theorem dense_place_at (a : Bool) (s : SourceData) (h : PTm 2) (τ y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (densePlaceBody a s h) τ (pairT y z) ≐ placeValue a s h τ y z := by
  simp only [densePlaceBody,inst2,subst_placeValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (placeValue a s h (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl τ,fst_pair y z,snd_pair y z] using [subst_placeValue]

/-- The complete place-first sum uses the original finite Mangoldt
observations with an independent prime log mesh. -/
theorem place_first (a : Bool) (s : SourceData) (w h : PTm 2) (y z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt s.twist y))
    (odd : Γ ⊢[PRAAx] par (scalarAt s.twist y) ≐ one)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (logs : Γ ⊢[PRAAx] weights w h (scalarAt s.far y) y z) :
    let Q := scalarAt s.conductor y
    let N := scalarAt s.far y
    Γ ⊢[PRAAx] TerminalPrimeGainTranspose.placeFirst (body a) (parameterBody a s) w N Q y ≐
      ap2 (sumF (densePlaceBody a s h)) Q (pairT y z) := by
  intro Q N
  unfold TerminalPrimeGainTranspose.placeFirst
  ipra_sum_congr [_inside] with [hd,odd,hQ,hx,hN,hb,div,logs] using [Q,N,subst_scalarAt,subst_weights]
  exact (column a s w h (var 0) (Syn.shift y) (Syn.shift z) hd odd hQ hx hN hb div logs).eqTrans
    (dense_place_at a s h (var 0) (Syn.shift y) (Syn.shift z)).eqSymm

/-- The weighted positive numerator at the exception-inclusive
bound, expressed through both literal dense place sums. -/
theorem supported_numerator (s : SourceData) (w h : PTm 2) (N y z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt s.twist y))
    (odd : Γ ⊢[PRAAx] par (scalarAt s.twist y) ≐ one)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (inside : Γ ⊢[PRAAx] le (scalarAt s.far y) N)
    (logs : Γ ⊢[PRAAx] weights w h (scalarAt s.far y) y z) :
    let F := scalarAt s.baseLogDen y
    let m := scalarAt s.lifts y
    let k := scalarAt s.rank y
    let Q := scalarAt s.conductor y
    let v := pairT y z
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*TerminalPrimeWeightSupport.column s w)) N y ≐
      (F*F)*m*(ap2 (sumF (densePlaceBody true s h)) Q v+k*ap2 (sumF (densePlaceBody false s h)) Q v) := by
  intro F m k Q v
  refine (TerminalOriginalGainTranspose.supported_transpose s w N y hQ hx hN hb div inside).eqTrans ?_
  exact congrMul (.eqRefl _) (congrAdd (place_first true s w h y z hd odd hQ hx hN hb div logs)
    (congrMul (.eqRefl k) (place_first false s w h y z hd odd hQ hx hN hb div logs)))

#print axioms supported_numerator
#print axioms place_first
#print axioms column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceAggregate
