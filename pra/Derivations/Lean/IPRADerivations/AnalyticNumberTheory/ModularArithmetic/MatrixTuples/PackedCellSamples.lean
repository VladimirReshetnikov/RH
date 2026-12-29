import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIndicator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # The distribution of scaled sample codes

A frame address z fixes a lattice. Discard samples that fail to
preserve this lattice and group the remaining weights by their
action on the deep quotient. Neither operation needs a polynomial
test, a signature, or a target residue. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalFiberSum (grouped)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def sampleArgs (p a m z y w : PTm n) :=
  pairT (pairT (pairT p a) (pairT m z)) (pairT y w)

def sampleCode (K : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  pieceCode (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s)) (sndT (sndT s))
    (inst2 K (var 0) (fstT (sndT (var 1))))

def sampleWeight (K W : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let v := sndT (var 1)
  let b := pieceIntegralBit (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s))
    (sndT (sndT s)) (inst2 K (var 0) (fstT v))
  multiply (natCode b) (inst2 W (var 0) (sndT v))

def cellMass (K W : PTm 2) (p a m z N y w j : PTm n) :=
  inst2 (grouped (sampleCode K) (sampleWeight K W)) j (pairT N (sampleArgs p a m z y w))

ipra_subst sampleArgs [subst_pairT]
ipra_subst cellMass [subst_inst2,subst_pairT,subst_sampleArgs]

theorem sampleCode_at (K : PTm 2) (p a m z y w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleCode K) i (sampleArgs p a m z y w) ≐
      pieceCode p a m z (inst2 K i y) := by
  ipra_eval! [sampleCode,sampleArgs,subst_pieceCode,subst_inst2]

theorem sampleWeight_at (K W : PTm 2) (p a m z y w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleWeight K W) i (sampleArgs p a m z y w) ≐
      multiply (natCode (pieceIntegralBit p a m z (inst2 K i y))) (inst2 W i w) := by
  ipra_eval! [sampleWeight,sampleArgs,subst_multiply,subst_natCode,subst_pieceIntegralBit,subst_inst2]

theorem sampleCode_covers (K : PTm 2) (a m z N y w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] covers (sampleCode K) N (size (pieceModulus p a) m m) (sampleArgs p a m z y w) := by
  unfold covers
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime,subst_inst2,subst_sampleArgs,subst_size,
    subst_pieceModulus]
  ipra_rw [sampleCode_at]
  exact localPack_lt _ _ _ _ hp

#print axioms sampleCode_at
#print axioms sampleWeight_at
#print axioms sampleCode_covers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
