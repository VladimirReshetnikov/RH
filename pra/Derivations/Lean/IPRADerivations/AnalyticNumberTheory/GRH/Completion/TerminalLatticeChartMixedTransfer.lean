import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSamples

/-! Transfer a single integer witness from the observed joint
moment to the computed power column, budgeting the common
cofactor before the independent observations are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open RationalIntegerNormalization (normalize)
open TerminalGeneratorHankel (images)
open TerminalGeneratorReadback (value)
open TerminalLatticeChart (nearInteger)

def fee (J m H : PTm n) := scalar (normalize (ZT.ofNat J) one) * (m * pw H m)
def precision (J m H D : PTm n) := (fee J m H + one) * D

ipra_subst fee
ipra_subst precision

theorem positive (J m H D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (precision J m H D) :=
  Common.one_le_mul _ _ (le_add_left _ _) hd

theorem closer (x y A D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] distanceBounded x y A ((A+one)*D))
    (h : Γ ⊢[PRAAx] nearInteger y ((A+one)*D)) :
    Γ ⊢[PRAAx] nearInteger x D := by
  have hr := Common.one_le_mul (A+one) D (le_add_left _ _) hd
  unfold nearInteger at h
  ipra_obtain w := h with [hr,hd,e]
  have v := distance_triangle_same _ _ _ _ _ _ hr e w
  have b := distance_radius_mono _ _ _ _ one _ hr hd (by ipra_le 0) v
  refine .exI (var 0) ?_
  simpa [one,ZT.subst] using b

theorem transferred (J B Y Z m i j H D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H)
    (e : Γ ⊢[PRAAx] matched B Y Z m j (precision J m H D))
    (h : Γ ⊢[PRAAx] nearInteger (scaled J (joint B Y m i j)) (precision J m H D)) :
    Γ ⊢[PRAAx] nearInteger (scaled J (moment B Z m i)) D := by
  have hr := positive J m H D hd
  have d := joint_error _ _ _ _ _ _ _ _ hi hH hr hb e
  exact closer _ _ _ _ hd (multiply_error _ _ _ _ _ _ hr (bound _) d) h

def observed (J B Y m j R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ nearInteger
    (scaled (Syn.shift J) (joint (Syn.shift B) (Syn.shift Y) (Syn.shift m) (var 0) (Syn.shift j)))
    (Syn.shift R))

ipra_subst observed [Syn.subst_shift,Syn.shift_subst]

theorem observed_row (p B Y Z m j H D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H)
    (e : Γ ⊢[PRAAx] matched B Y Z m j (precision (cofactor p (spacing Z m)) m H D))
    (h : Γ ⊢[PRAAx] observed (cofactor p (spacing Z m)) B Y m j
      (precision (cofactor p (spacing Z m)) m H D)) :
    Γ ⊢[PRAAx] integerRow p B Z m D := by
  unfold integerRow
  ipra_enter [hi] with [hH,hd,hb,e,h]
  ipra_scope i sh Δ shifting [B,Y,Z,m,j,H,D]
  ipra_specialize h at i as a with [hi] using [observed]
  exact transferred _ _ _ _ _ _ _ _ _ hi hH hd hb e a

#print axioms observed_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
