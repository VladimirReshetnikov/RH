import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimePrefixRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistColumnGuards

/-! Cancellation along each arithmetic progression of a twisted
character. A native character sample is constant along a progression
modulo its conductor. Multiplication by the inverse of that conductor
turns the remaining Legendre factor into a translated prime character. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeProgression

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul rem_add_congr rem_mul_congr2)
open ChangedLevelCharacterSamples (sample subst_sample)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open JacobiCharacter (congr_argument)
open PrimeRemainderTwistColumnGuards (inverse_positive_unit)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaNativeCharacterProduct (prime_character_mul)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist sample_congr_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q o d c : PTm n) := pairT (pairT q o) (pairT d c)
def body : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  nativeTwist (fstT a) (sndT a) (fstT b) (sndT b) (succ (var 0))

ipra_subst data

theorem body_at (q o d c i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data q o d c) ≐ nativeTwist q o d c (succ i) := by
  simp only [body, data, inst2, subst_nativeTwist, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT q o) (pairT d c)
  have b := snd_pair (Γ := Γ) (pairT q o) (pairT d c)
  ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst a).eqTrans (fst_pair q o), (congrSnd a).eqTrans (snd_pair q o),
      (congrFst b).eqTrans (fst_pair d c), (congrSnd b).eqTrans (snd_pair d c), .eqRefl _]
    using [subst_nativeTwist]

def start (q d r : PTm n) := pred (inv q d*succ r)

theorem start_spec (q d r : PTm n)
    (hd : Γ ⊢[PRAAx] le two d) (cop : Γ ⊢[PRAAx] gcd q d ≐ one) :
    Γ ⊢[PRAAx] rem (q*succ (start q d r)) d ≐ rem (succ r) d := by
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _
    (inverse_positive_unit q d hd cop).andE₁ (Common.one_le_succ r))
  have move := rem_mul_congr2 (Common.pos_of_two_le hd) (inv_spec hd cop) (.eqRefl (rem (succ r) d))
  refine (congrAp2 remF (congrMul (.eqRefl q) pos.eqSymm) (.eqRefl d)).eqTrans ?_
  exact (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl d)).eqTrans
    (move.eqTrans (congrAp2 remF (one_mul _) (.eqRefl d)))

def factor (q o d c r : PTm n) := qmul (primeCharacter d q) (sample q o c (succ r))

ipra_subst factor [subst_qmul, subst_primeCharacter, subst_sample]

theorem factor_bound (q o d c r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (factor q o d c r) two one := by
  have hU := unit_positive (Γ := Γ) zero
  have h : Γ ⊢[PRAAx] bounded (sample q o c (succ r)) two one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (by ipra_le! with [hU]) (sample_bound q o c (succ r) zero (Common.pos_of_one_le hq) ho late)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one (character_unit d q) h)

/-- The translation is exact even when the prime divides the term. -/
theorem progression_at (q o d c r h i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (offset : Γ ⊢[PRAAx] rem (q*succ h) d ≐ rem (succ r) d) :
    Γ ⊢[PRAAx] inst2 body (q*i+r) (data q o d c) ≐
      qmul (factor q o d c r) (primeCharacter d (succ (h+i))) := by
  have dp := Common.pos_of_two_le hd.andE₁
  have same : Γ ⊢[PRAAx] rem (succ (q*i+r)) d ≐ rem (q*succ (h+i)) d := by
    have move := rem_add_congr dp (.eqRefl (rem (q*i) d)) offset.eqSymm
    exact (congrAp2 remF (by ipra_ring) (.eqRefl d)).eqTrans
      (move.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl d)))
  have qr : Γ ⊢[PRAAx] rem (succ (q*i+r)) q ≐ rem (succ r) q :=
    (congrAp2 remF (by ipra_ring) (.eqRefl q)).eqTrans (rem_add_mul (Common.pos_of_one_le hq) i (succ r))
  ipra_rcases congr_argument dp same as ⟨hp, hn⟩
  have shift : Γ ⊢[PRAAx] primeCharacter d (succ (q*i+r)) ≐ primeCharacter d (q*succ (h+i)) := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [hp, hn] using [subst_signedPoint]
  exact (body_at q o d c _).eqTrans
    ((qmul_congr (shift.eqTrans (prime_character_mul d q (succ (h+i)) hd odd).eqSymm)
      (sample_congr_residue q o c _ _ qr)).eqTrans (swap_last _ _ _))

#print axioms start_spec
#print axioms factor_bound
#print axioms progression_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeProgression
