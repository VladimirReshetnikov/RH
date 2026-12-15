import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockFractions

/-! # Packing and selecting graded rational power terms -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Foundations.SequenceProducts
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalDivision (multiply_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerIndices (v : PTm n) := fstT (fstT v)
def powerLength (v : PTm n) := sndT (fstT v)
def powerGrades (v : PTm n) := fstT (fstT (sndT v))
def powerValues (v : PTm n) := sndT (fstT (sndT v))
def powerExtra (v : PTm n) := fstT (sndT (sndT v))
def powerScalar (v : PTm n) := sndT (sndT (sndT v))

ipra_subst powerIndices
ipra_subst powerLength
ipra_subst powerGrades
ipra_subst powerValues
ipra_subst powerExtra
ipra_subst powerScalar

def powerTerm (p W D v : PTm n) :=
  multiply (powerScalar v) (powerFraction p W D (powerIndices v) (powerGrades v)
    (powerValues v) (powerLength v) (powerExtra v))
ipra_subst powerTerm [subst_multiply]

def selectedGrades (p v : PTm n) :=
  pairT (blockMap blockLast p (powerIndices v) (powerGrades v) (powerLength v)) (powerLength v)
ipra_subst selectedGrades

def selectedWeight (p W D v : PTm n) :=
  powerWeight p W D (powerIndices v) (powerGrades v) (powerValues v)
    (powerLength v) (powerExtra v) (powerScalar v)
ipra_subst selectedWeight

def selectedValues (p W D v : PTm n) :=
  pairT (selectedWeight p W D v) (blockMap blockLast p (powerIndices v) (powerValues v) (powerLength v))
ipra_subst selectedValues

theorem power_term_eq (p W D v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] powerTerm p W D v ≐ expansionTerm p W D (selectedGrades p v) (selectedValues p W D v) := by
  unfold expansionTerm selectedGrades selectedValues
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_multiply,subst_gradedExponentialTerm]
  exact power_fraction_split _ _ _ _ _ _ _ _ _ hp hW hD

#print axioms power_term_eq

def packPower (J i G Z t a : PTm n) :=
  pairT (pairT J i) (pairT (pairT G Z) (pairT t a))
ipra_subst packPower

theorem pack_length (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerLength (packPower J i G Z t a) ≐ i :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem pack_scalar (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerScalar (packPower J i G Z t a) ≐ a :=
  (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

theorem pack_indices (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerIndices (packPower J i G Z t a) ≐ J :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem pack_grades (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerGrades (packPower J i G Z t a) ≐ G :=
  (congrFst ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (fst_pair _ _)

theorem pack_values (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerValues (packPower J i G Z t a) ≐ Z :=
  (congrSnd ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)

theorem pack_extra (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerExtra (packPower J i G Z t a) ≐ t :=
  (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem pack_term (p W D J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerTerm p W D (packPower J i G Z t a) ≐
      multiply a (powerFraction p W D J G Z i t) := by
  unfold powerTerm
  ipra_rw [pack_scalar,pack_indices,pack_grades,pack_values,pack_length,pack_extra] using [subst_multiply,subst_powerFraction]

def emptyPack : PTm n := packPower zero zero zero zero zero scalarZero
ipra_subst emptyPack

theorem empty_pack_term (p W D : PTm n) :
    Γ ⊢[PRAAx] powerTerm p W D emptyPack ≐ scalarZero :=
  (pack_term _ _ _ _ _ _ _ _ _).eqTrans (multiply_zero_left _)

#print axioms pack_term
#print axioms empty_pack_term

end LeanProofs.IPRA.Analysis.GradedExponential
