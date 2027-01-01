import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingReindexedPowers
import IPRADerivations.Foundations.KroneckerCoordinates
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Integer coefficient maps for relabelled Kronecker variables

Read source multiplicities in radix b and assign source variable i the
target place value t raised to the label at i. The resulting matrix sums
coefficients at equal target exponents. The labels need not be distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.GaussianKroneckerPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.KroneckerEncoding (placeValue place_value_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence entry subst_entry)
open GaussianFillingAction (monomialColumn subst_monomialColumn)
open GaussianIntegerCells (integerRect)
open GaussianPowerColumn (powerColumn subst_powerColumn reindexedPowerColumn subst_reindexedPowerColumn
  reindexedAction reindexed_coefficients select_integer)
open GaussianRationalHorner (canonical subst_canonical)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (canonicalCells)
open SpreadMatrixTrace (same subst_same chain pre)
open SpreadRestriction (select subst_select)
open TerminalFillingKronecker (weightOfLabel weighted_labels_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ρ t b N B C m r s i z : PTm n}

private def relabelBody : PTm 2 :=
  power (sndT (sndT (var 1))) (pw (fstT (sndT (var 1))) (entry (fstT (var 1)) (var 0)))

def relabelValues (ρ t z N : PTm n) := sequence relabelBody N (pairT ρ (pairT t z))

ipra_subst relabelValues [subst_sequence]

theorem relabelValues_at (ρ t z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (relabelValues ρ t z N) i ≐ power z (pw t (entry ρ i)) := by
  ipra_seq hi [relabelBody,subst_power,pw,subst_ap2,subst_entry]

theorem relabel_entries (ρ t z N : PTm n) :
    Γ ⊢[PRAAx] powerEntries (weightOfLabel placeValue) (pairT ρ t) (relabelValues ρ t z N) z N := by
  ipra_enter [hi] using [powerEntries,subst_pairT,subst_entry,subst_power,subst_inst2,subst_relabelValues]
  refine (relabelValues_at _ _ _ hi).eqTrans (congrAp2 powerF ?_ (.eqRefl _))
  exact ((weighted_labels_body_at placeValue _ _ _).eqTrans (by rw [place_value_at]; exact .eqRefl _)).eqSymm

theorem relabel_column (ρ t b N z s : PTm n) :
    Γ ⊢[PRAAx] same (monomialColumn (relabelValues ρ t z N) b N s)
      (reindexedPowerColumn (reindexedDegrees (weightOfLabel placeValue))
        (degreeData b N (pairT ρ t)) z s) s one :=
  monomial_reindexed_column b s (relabel_entries ρ t z N)

def relabelMatrix (ρ t b N s r : PTm n) :=
  select (reindexedDegrees (weightOfLabel placeValue)) s r (degreeData b N (pairT ρ t))

ipra_subst relabelMatrix [subst_select,subst_degreeData]

theorem relabel_integer (ρ t b N s r : PTm n) :
    Γ ⊢[PRAAx] integerRect (relabelMatrix ρ t b N s r) s r :=
  select_integer _ _ _ _

def relabelAction (ρ t b N B C m r s : PTm n) :=
  Fm.all (canonical (var 0) ⟶
    same (rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift r))
        (Syn.shift m) (Syn.shift r) one)
      (rightMap (Syn.shift C)
        (monomialColumn (relabelValues (Syn.shift ρ) (Syn.shift t) (var 0) (Syn.shift N))
          (Syn.shift b) (Syn.shift N) (Syn.shift s)) (Syn.shift m) (Syn.shift s) one)
      (Syn.shift m) one)

ipra_subst relabelAction [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_same,
  subst_rightMap,subst_powerColumn,subst_monomialColumn,subst_relabelValues]

theorem relabelAction_at (h : Γ ⊢[PRAAx] relabelAction ρ t b N B C m r s)
    (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] same (rightMap B (powerColumn z r) m r one)
      (rightMap C (monomialColumn (relabelValues ρ t z N) b N s) m s one) m one := by
  ipra_elim h at z with [hc] using [relabelAction,subst_canonical,subst_same,subst_rightMap,
    subst_powerColumn,subst_monomialColumn,subst_relabelValues]

theorem relabel_coefficients (hB : Γ ⊢[PRAAx] canonicalCells B m r)
    (h : Γ ⊢[PRAAx] relabelAction ρ t b N B C m r s) :
    Γ ⊢[PRAAx] same B (rightMap C (relabelMatrix ρ t b N s r) m s r) m r := by
  unfold relabelMatrix
  refine reindexed_coefficients hB ?_
  ipra_enter [hc] with [h] using [reindexedAction,subst_relabelAction,subst_canonical,subst_same,
    subst_rightMap,subst_powerColumn,subst_reindexedPowerColumn,subst_degreeData,subst_pairT]
  exact chain (relabelAction_at h hc) (pre _ _ (relabel_column _ _ _ _ _ _))

#print axioms subst_relabelValues
#print axioms relabelValues_at
#print axioms relabel_entries
#print axioms relabel_column
#print axioms subst_relabelMatrix
#print axioms relabel_integer
#print axioms subst_relabelAction
#print axioms relabelAction_at
#print axioms relabel_coefficients

end LeanProofs.IPRA.Analysis.GaussianKroneckerPowers
