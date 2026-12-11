import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusCutoffInverse

/-! The finite Möbius convolution for the actual positive-index theta coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCutoffInverse

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianMobiusCutoffInverse (paid hyperbola cutoff_inverse)
open GaussianMobiusReciprocal (productsClose)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterData subst_characterData)
open TwistThetaCoefficientPhaseTransfer (subst_phaseClock)
open TwistThetaNativeDirichletProduct (value positiveBody positive_at value_product productBudget subst_value subst_productBudget)
open TwistThetaRightDirichletPrefix (prefixData subst_prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem products_close (q o d c m K r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] productsClose positiveBody (prefixData d (characterData q o c s) r w B) m K
      productBudget (unit r) := by
  unfold productsClose
  ipra_enter [_hi, hDiv] with [hq, ho, hd, hodd, late, hm, hB, hw]
    using [subst_count, subst_phaseClock, subst_re, subst_prefixData, subst_characterData, subst_unit, subst_productBudget]
  ipra_scope a sh Δ
  let M := sh m
  let b := quo M a
  ipra_rcases hDiv as ⟨ha, remZero⟩
  have product : Δ ⊢[PRAAx] M ≐ a*b :=
    (div_mod_at (x := M) ha).andE₁.eqTrans ((congrAdd (.eqRefl (a*b)) remZero).eqTrans (add_zero (a*b)))
  have dvdA : Δ ⊢[PRAAx] dvd (succ (pred a)) M :=
    (congrAp2 remF (.eqRefl M) ha.eqSymm).eqTrans remZero
  have aLe : Δ ⊢[PRAAx] le a M := le_congr ha.eqSymm (.eqRefl M) (dvd_le dvdA hm)
  have hb : Δ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_one_le
    (Division.le_quo_of_mul_le ha (le_congr (Common.mul_one_right a).eqSymm (.eqRefl M) aLe))
  have near := value_product (sh q) (sh o) (sh d) (sh c) a b (sh r) (sh w) (sh B) hq ho hd hodd late ha hb hB hw
  have readA := positive_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) a (sh r) (sh s) (sh w) (sh B) ha
  have readB := positive_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) b (sh r) (sh s) (sh w) (sh B) hb
  have readM := positive_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) M (sh r) (sh s) (sh w) (sh B) hm
  have atProduct : Δ ⊢[PRAAx] value (sh q) (sh o) (sh d) (sh c) (a*b) (sh r) (sh w) (sh B) ≐
      value (sh q) (sh o) (sh d) (sh c) M (sh r) (sh w) (sh B) := by
    ipra_congr (value (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
      with [Prf.eqRefl (sh q), Prf.eqRefl (sh o), Prf.eqRefl (sh d), Prf.eqRefl (sh c),
        product.eqSymm, Prf.eqRefl (sh r), Prf.eqRefl (sh w), Prf.eqRefl (sh B)] using [subst_value]
  exact distance_congr (qmul_congr readA.eqSymm readB.eqSymm) (atProduct.eqTrans readM.eqSymm)
    (.eqRefl _) (.eqRefl _) near

/-- Use the original native character clock and reciprocal-power clock
throughout the positive divisors of every coefficient in the cutoff. -/
theorem native_paid (q o d c X r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] paid positiveBody (prefixData d (characterData q o c s) r w B) X
      productBudget (unit r) := by
  unfold paid
  ipra_enter [_hi] with [hq, ho, hd, hodd, late, hB, hw]
    using [subst_count, subst_phaseClock, subst_re, subst_prefixData, subst_characterData, subst_unit, subst_productBudget]
  ipra_scope i sh Δ
  exact products_close (Γ := Δ) (sh q) (sh o) (sh d) (sh c) (succ i) (succ (succ i))
    (sh r) (sh s) (sh w) (sh B) hq ho hd hodd late (Common.succ_pos i) hB hw

/-- The native hyperbolic Möbius convolution differs from its literal
unit row by an explicit dyadic error. -/
theorem native_cutoff_inverse (q o d c X K r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le (succ X) K) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] distanceBounded (hyperbola true positiveBody x K X)
      (qadd (hyperbola false positiveBody x K X) (qmul (inst2 positiveBody one x) qone))
      (X*(succ X*productBudget+succ X*productBudget)) (unit r) :=
  cutoff_inverse positiveBody _ K X productBudget (unit r) hX hK (unit_positive r)
    (native_paid q o d c X r s w B hq ho hd hodd late hB hw)

#print axioms native_paid
#print axioms native_cutoff_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCutoffInverse
