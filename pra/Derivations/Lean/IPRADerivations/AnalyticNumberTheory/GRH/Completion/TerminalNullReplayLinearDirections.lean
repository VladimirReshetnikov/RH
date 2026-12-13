import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearMatrix

/-! Place the charged direction rows at the chosen scale. The input
factor X is allowed to vary with the source variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (Y b i : PTm n) := cell Y (slotSite b i) (slotHeight b i)
ipra_subst block

def slope (p F S H Y X b m i a : PTm n) :=
  liftMul p F S H (cell (block Y b i) (slotOrdinal b i) a) (entry X (linearIndex b m i a))
ipra_subst slope

def packed (p F S H Y C X b m : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H))
    (pairT (pairT Y C) (pairT X (pairT b m)))
ipra_subst packed

def direction : PTm 3 :=
  let i := fstT (var 2)
  let u := fstT (sndT (var 2))
  let v := sndT (sndT (var 2))
  let b := fstT (sndT (sndT v))
  let m := sndT (sndT (sndT v))
  ReplaySource.charge (sndT (fstT v)) b i *
    entry (slope (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
      (fstT (fstT v)) (fstT (sndT v)) b m i (var 0)) (var 1)

theorem direction_at (p F S H Y C X b m i a l : PTm n) :
    Γ ⊢[PRAAx] inst3 direction a l (pairT i (packed p F S H Y C X b m)) ≐
      ReplaySource.charge C b i * entry (slope p F S H Y X b m i a) l := by
  ipra_eval [direction,packed,ReplaySource.subst_charge,subst_entry,subst_slope]

#print axioms direction_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
