import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTransfer

/-! For one prime choose one labelled list Y of conjugate
observations for the charged element. The same labels are used
in every mixed sum, regardless of the exponent. -/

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

def trial (p B Y X m j H D : PTm n) :=
  let Z := orbit X m j
  let J := cofactor p (spacing Z m)
  let R := precision J m H D
  matched B Y Z m j R ⋏ observed J B Y m j R

def trials (p B Y X m L H D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ trial (Syn.shift p) (Syn.shift B) (Syn.shift Y)
    (Syn.shift X) (Syn.shift m) (var 0) (Syn.shift H) (Syn.shift D))

def conjugates (p B X m L H D : PTm n) :=
  Fm.ex (trials (Syn.shift p) (Syn.shift B) (var 0) (Syn.shift X)
    (Syn.shift m) (Syn.shift L) (Syn.shift H) (Syn.shift D))

ipra_subst trial
ipra_subst trials [Syn.subst_shift,Syn.shift_subst]
ipra_subst conjugates [Syn.subst_shift,Syn.shift_subst]

theorem from_trials (p B Y X m L H D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H) (h : Γ ⊢[PRAAx] trials p B Y X m L H D) :
    Γ ⊢[PRAAx] integerOrbit p B X m L D := by
  unfold integerOrbit
  ipra_enter [hj] with [hH,hd,hb,h]
  ipra_scope j sh Δ shifting [p,B,Y,X,m,H,D]
  ipra_specialize h at j as a with [hj] using [trials]
  exact observed_row p' B' Y' (orbit X' m' j) m' j H' D' hH hd hb a.andE₁ a.andE₂

theorem from_conjugates (p B X m L H D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] images B m H) (h : Γ ⊢[PRAAx] conjugates p B X m L H D) :
    Γ ⊢[PRAAx] integerOrbit p B X m L D := by
  unfold conjugates at h
  ipra_obtain a := h with [hH,hd,hb]
  exact from_trials _ _ _ _ _ _ _ _ hH hd hb a

#print axioms from_conjugates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
