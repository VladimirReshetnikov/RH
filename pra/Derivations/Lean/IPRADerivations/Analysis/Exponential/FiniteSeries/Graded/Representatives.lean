import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ExpansionPrecision

/-! Replace each natural coordinate by its remainder at the chosen
precision plus any multiple of the modulus. The replacement can
vary with both the term and the factor. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open RationalDeterminantPrimeIntegral (integral)
open RationalDeterminantPrimeCongruence (subst_sameResidueModulo)
open private same_residue_of_integral from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
open GRH.TerminalJetResidueProducts (equalResidues subst_equalResidues)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def representativeBody : PTm 2 :=
  let q := fstT (var 1)
  let X := fstT (sndT (var 1))
  let R := sndT (sndT (var 1))
  rem (entry X (var 0)) q + q * entry R (var 0)

def representatives (q d X R : PTm n) := sequence representativeBody d (pairT q (pairT X R))
ipra_subst representatives [subst_sequence]

theorem representative_at (q d X R i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (representatives q d X R) i ≐ rem (entry X i) q + q * entry R i := by
  refine (sequence_decode representativeBody hi).eqTrans ?_
  ipra_eval [representativeBody,subst_entry]

theorem representative_residues (q d X R : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] equalResidues q d X (representatives q d X R) := by
  unfold equalResidues
  ipra_enter [hi] with [pos] using [subst_representatives,subst_entry]
  have hq := Common.pos_of_one_le pos
  ipra_scope i sh Δ shifting [q,d,X,R]
  have eq := representative_at q' d' X' R' i hi
  exact ((congrAp2 remF eq (.eqRefl q')).eqTrans
    ((Division.div_mod_add_mul (x := rem (entry X' i) q') (k := entry R' i) hq).andE₂.eqTrans
      (Division.rem_idempotent (x := entry X' i) hq))).eqSymm

private def reselectBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let l := entry (sndT (fstT (var 1))) (var 0)
  let x := entry (fstT (sndT (var 1))) (var 0)
  let r := entry (sndT (sndT (var 1))) (var 0)
  pairT (fstT x) (representatives q (sndT l) (sndT x) r)

def reselect (q L X R N : PTm n) :=
  sequence reselectBody N (pairT (pairT q L) (pairT X R))
ipra_subst reselect [subst_sequence]

theorem reselect_at (q L X R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (reselect q L X R N) i ≐
      pairT (fstT (entry X i)) (representatives q (sndT (entry L i)) (sndT (entry X i)) (entry R i)) := by
  refine (sequence_decode reselectBody hi).eqTrans ?_
  ipra_eval [reselectBody,subst_representatives,subst_entry]

theorem reselect_match (p k W D I L X R N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (hw : Γ ⊢[PRAAx] integral p (fstT (entry X i)))
    (hx : Γ ⊢[PRAAx] gradedList p W D I (fstT (entry L i)) (sndT (entry X i)) (sndT (entry L i))) :
    Γ ⊢[PRAAx] expansionMatch p k W D I (entry L i) (entry X i)
      (entry (reselect (pw p (succ k)) L X R N) i) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have e := reselect_at (pw p (succ k)) L X R N i hi
  unfold expansionMatch
  have ew := e.fstE
  have ez := e.sndE
  ipra_rw [ew,ez] using [subst_sameResidueModulo,subst_equalResidues]
  exact .andI (same_residue_of_integral _ _ _ (pw_pos' pos _) hw)
    (.andI hx (representative_residues _ _ _ _ (Common.one_le_of_pos (pw_pos' pos _))))

#print axioms representative_at
#print axioms representative_residues
#print axioms reselect_at
#print axioms reselect_match

end LeanProofs.IPRA.Analysis.GradedExponential
