import IPRADerivations.Algebra.FiniteSeries.JetDivisibility
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Dividing a `p`-divisible series by `p` coordinatewise

At modulus `q = p·M`, a coefficient `A = p·V` has every residue
coordinate divisible by `p`, so dividing each coordinate by `p` gives a
coefficient `Q` with `p·Q = A`. The quotient is an explicit term, built
without the existential witness `V`. Applied to each row of a
normalized `p`-divisible series `Y`, it gives `Y₁` with `(p·1)·Y₁ = Y`.
When row one of `Y` is `p·1`, the row one of `Y₁` acts as the identity on
`p·1`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `rem (p·v) (p·M) = p · rem v M`. -/
theorem rem_scaled (p M v : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem (p * v) (p * M) ≐ p * rem v M := by
  have hd := Common.pos_of_one_le hp
  have he := Common.pos_of_one_le hM
  have split := Prf.andE₂ (Division.div_mod_mul (x := p * v) hd he)
  have exact := div_mod_unique_at (x := p * v) (q := v) (r := zero) hd
    (add_zero _).eqSymm (Order.zero_lt_of_eq_succ hd)
  exact split.eqTrans ((congrAdd (congrMul (.eqRefl _)
    (congrAp2 remF (Prf.andE₁ exact) (.eqRefl _))) (Prf.andE₂ exact)).eqTrans (add_zero _))

/-- Multiplying back the quotient of a reduced multiple of `p`. -/
theorem quotient_digit (p M q a v : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le one M)
    (factor : Γ ⊢[PRAAx] q ≐ p * M) (ha : Γ ⊢[PRAAx] a ≐ rem (p * v) q) :
    Γ ⊢[PRAAx] rem (p * quo a p) q ≐ rem (p * v) q := by
  have hd := Common.pos_of_one_le hp
  have hq : Γ ⊢[PRAAx] le one q :=
    le_congr (.eqRefl _) factor.eqSymm (Common.one_le_mul _ _ hp hM)
  have red : Γ ⊢[PRAAx] rem (p * v) q ≐ p * rem v M :=
    (congrAp2 remF (.eqRefl _) factor).eqTrans (rem_scaled p M v hp hM)
  have quot : Γ ⊢[PRAAx] quo a p ≐ rem v M :=
    Division.quo_eq_mul hd (ha.eqTrans red)
  refine (congrAp2 remF (congrMul (.eqRefl _) quot) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF red.eqSymm (.eqRefl _)).eqTrans ?_
  exact Division.rem_idempotent (Common.pos_of_one_le hq)

def coordQuotientBody : PTm 2 := quo (entry (sndT (var 1)) (var 0)) (fstT (var 1))

/-- Divide every residue coordinate of `A` by `p`. -/
def coordQuotient (p F A : PTm n) : PTm n := sequence coordQuotientBody F (pairT p A)
ipra_subst coordQuotient [subst_sequence,subst_pairT]

theorem coord_quotient_at (p F A l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (coordQuotient p F A) l ≐ quo (entry A l) p := by
  refine (sequence_decode coordQuotientBody hl).eqTrans ?_
  ipra_eval [coordQuotientBody,subst_entry]

theorem coord_quotient_congr (p F : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coordQuotient p F A ≐ coordQuotient p F B := by
  ipra_rw [h] using [subst_coordQuotient]

variable [Coefficients] [CoordinateCoefficients]

/-- `p` times the coordinate quotient of a multiple of `p` is the multiple. -/
theorem coord_quotient_scale (p M q F A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hM : Γ ⊢[PRAAx] le one M) (factor : Γ ⊢[PRAAx] q ≐ p * M)
    (div : Γ ⊢[PRAAx] coeffDivisible q F p A) :
    Γ ⊢[PRAAx] coeffScale q F p (coordQuotient p F A) ≐ A := by
  rw [CoordinateCoefficients.coordinate_scale]
  unfold coeffDivisible at div
  ipra_obtain row := div with [hp,hM,factor] using [subst_coeffScale,subst_scalarVector,subst_coordQuotient]
  rw [CoordinateCoefficients.coordinate_scale] at row hp hM factor ⊢
  refine Prf.eqTrans ?_ row.eqSymm
  refine packed_vectors_eq_of_entries _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hM,factor,row] using [subst_scalarVector,subst_coordQuotient,subst_entry]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  refine (congrAp2 remF (congrMul (.eqRefl _) (coord_quotient_at _ _ _ _ hl)) (.eqRefl _)).eqTrans ?_
  exact quotient_digit _ _ _ _ _ hp hM factor
    ((entry_congr row (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ hl))

/-- The quotient of zero is zero. -/
theorem coord_quotient_zero (p q F : PTm n) :
    Γ ⊢[PRAAx] coordQuotient p F (coeffZero q F) ≐ coeffZero q F := by
  rw [CoordinateCoefficients.coordinate_zero]
  refine packed_vectors_eq_of_entries _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_coordQuotient,subst_digitRows,subst_entry]
  ipra_scope l sh Δ shifting [p,q,F]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  refine (coord_quotient_at _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 quoF z (.eqRefl _)).eqTrans ((quo_zero _).eqTrans z.eqSymm)

def jetCoordQuotientBody : PTm 2 :=
  coordQuotient (fstT (var 1)) (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0))

/-- Divide every row of a series by `p`. -/
def jetCoordQuotient (p F N Y : PTm n) : PTm n :=
  sequence jetCoordQuotientBody N (pairT p (pairT F Y))
omit [Coefficients] [CoordinateCoefficients] in
ipra_subst jetCoordQuotient [subst_sequence,subst_pairT]

omit [Coefficients] [CoordinateCoefficients] in
theorem jet_coord_quotient_at (p F N Y i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetCoordQuotient p F N Y) i ≐ coordQuotient p F (entry Y i) := by
  refine (sequence_decode jetCoordQuotientBody hi).eqTrans ?_
  ipra_eval [jetCoordQuotientBody,subst_coordQuotient,subst_entry]

/-- `(p·1) · Y₁ = Y` for a normalized `p`-divisible series `Y`. -/
theorem jet_coord_quotient_act (p M q F R S N Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hM : Γ ⊢[PRAAx] le one M) (factor : Γ ⊢[PRAAx] q ≐ p * M) (hF : Γ ⊢[PRAAx] le one F)
    (div : Γ ⊢[PRAAx] jetDivisible q F p N Y)
    (fix : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) Y ≐ Y) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffScalar q F R S p) (jetCoordQuotient p F N Y) ≐ Y := by
  have hq : Γ ⊢[PRAAx] le one q :=
    le_congr (.eqRefl _) factor.eqSymm (Common.one_le_mul _ _ hp hM)
  refine Prf.eqTrans ?_ fix
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hM,factor,hF,div,hq] using
    [subst_jetAct,subst_jetCoordQuotient,subst_coeffScalar,subst_coeffUnit,subst_entry,subst_jetDivisible]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_coord_quotient_at _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (coord_quotient_scale _ _ _ _ _ hp hM factor (jet_divisible_at _ _ _ _ _ _ div hi))

/-- Row zero of the quotient of a series without constant term vanishes. -/
theorem jet_coord_quotient_low (p q F N Y : PTm n) (low : Γ ⊢[PRAAx] jetVanish q F N Y one) :
    Γ ⊢[PRAAx] jetVanish q F N (jetCoordQuotient p F N Y) one := by
  unfold jetVanish
  ipra_enter [hi,h1] with [low] using [subst_jetVanish,subst_jetCoordQuotient,subst_entry,subst_coeffZero]
  exact (jet_coord_quotient_at _ _ _ _ _ hi).eqTrans
    ((coord_quotient_congr _ _ (jet_vanish_at _ _ _ _ _ _ low hi h1)).eqTrans (coord_quotient_zero _ _ _))

omit [CoordinateCoefficients] in
/-- A coefficient whose `p`-multiple is `p·1` acts as the identity on `p·1`. -/
theorem scalar_fixed_of_scale (q F R S p z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] coeffScale q F p z ≐ coeffScalar q F R S p) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F R S p) z ≐ coeffScalar q F R S p := by
  have pos := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  refine (coeff_scalar_left q F R S p u z pos).eqTrans ?_
  refine (coeff_scalar_right q F R S p u z pos hF).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) h).eqTrans ?_
  refine (coeff_scalar_right q F R S p u u pos hF).eqTrans ?_
  exact scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR)

/-- The linear row of the quotient of a series with linear row `p·1`. -/
theorem jet_coord_quotient_tangent (p M q F R S N Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hM : Γ ⊢[PRAAx] le one M) (factor : Γ ⊢[PRAAx] q ≐ p * M)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt one N) (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScalar q F R S p) :
    let s := coeffScalar q F R S p
    Γ ⊢[PRAAx] coeffMul q F R S s (entry (jetCoordQuotient p F N Y) one) ≐ s := by
  intro s
  have div : Γ ⊢[PRAAx] coeffDivisible q F p (entry Y one) := coeff_divisible_of_scale _ _ _ _ _ tan
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_coord_quotient_at _ _ _ _ _ hN)).eqTrans ?_
  exact scalar_fixed_of_scale _ _ _ _ _ _ hq hF hR
    ((coord_quotient_scale _ _ _ _ _ hp hM factor div).eqTrans tan)

#print axioms rem_scaled
#print axioms coord_quotient_scale
#print axioms coord_quotient_zero
#print axioms jet_coord_quotient_act
#print axioms jet_coord_quotient_low
#print axioms jet_coord_quotient_tangent

end LeanProofs.IPRA.Algebra.FiniteSeries
