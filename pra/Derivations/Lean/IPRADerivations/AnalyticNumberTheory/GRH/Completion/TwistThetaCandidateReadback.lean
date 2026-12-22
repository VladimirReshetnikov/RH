import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairExpansion

/-! On a twist prime the reflected theta row is the original prime
Jacobi row. The finite sum keeps its coefficients and input cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCandidateReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianSignedPoint (signed_congr_parts)
open JacobiCharacter (positive negative subst_positive subst_negative prime_parts)
open TwistOddPartSquare (oddPart)
open TwistPairReciprocity (reflected_parts)
open TwistReciprocity (reflected_at_positive)
open TwistReflectedPairProduct (odd_part_pos)
open TwistThetaPairExpansion (signedPoint subst_signedPoint character thetaTerm subst_thetaTerm
  rowData subst_rowData thetaBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Jacobi character at the prime denominator. -/
def primeCharacter (q a : PTm n) : PTm n := signedPoint (positive q a) (negative q a)

ipra_subst primeCharacter

theorem character_scalar (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] primeCharacter P a ≐ signedPoint (inst2 quadP a P) (inst2 quadM a P) := by
  have bits := prime_parts P a hp
  exact signed_congr_parts bits.andE₁ bits.andE₂

/-- The two literal Jacobi sign parts agree at every positive input of
a candidate prime in class seven modulo eight. -/
theorem character_at_candidate (X i a : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hq : Γ ⊢[PRAAx] Primes.prime (succ i))
    (residue : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] character X a i ≐ primeCharacter (succ i) a := by
  have reflected := reflected_parts X (oddPart a) i (Common.one_le_of_pos (odd_part_pos a ha)) hi
  have prime := reflected_at_positive a (succ i) ha hq residue
  exact signed_congr_parts (reflected.andE₁.eqTrans prime.andE₁.eqSymm)
    (reflected.andE₂.eqTrans prime.andE₂.eqSymm)

/-- The same coefficient multiplied by the original prime character. -/
def primeThetaTerm (f : PTm 2) (q x a : PTm n) : PTm n :=
  qmul (inst2 f a x) (primeCharacter q (succ a))

ipra_subst primeThetaTerm

def primeThetaBody (f : PTm 2) : PTm 2 := primeThetaTerm f (fstT (var 1)) (sndT (var 1)) (var 0)

theorem prime_body_at (f : PTm 2) (q x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeThetaBody f) a (pairT q x) ≐ primeThetaTerm f q x a := by
  simp only [primeThetaBody, inst2, subst_primeThetaTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [fst_pair, snd_pair]

/-- The reflected and original prime rows agree term by term. -/
theorem theta_body_at_candidate (f : PTm 2) (X i x a : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (hq : Γ ⊢[PRAAx] Primes.prime (succ i)) (residue : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] inst2 (thetaBody f) a (rowData X i x) ≐ inst2 (primeThetaBody f) a (pairT (succ i) x) := by
  have row : Γ ⊢[PRAAx] inst2 (thetaBody f) a (rowData X i x) ≐ thetaTerm f X i x a := by
    simp only [thetaBody, inst2, subst_thetaTerm, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, rowData]
    ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]
  have changeCharacter := character_at_candidate X i (succ a) hi (Common.succ_pos a) hq residue
  exact row.eqTrans ((qmul_congr (.eqRefl _) changeCharacter).eqTrans (prime_body_at f (succ i) x a).eqSymm)

/-- Exact finite theta sum at a candidate. The original prime evaluator
uses the same coefficient body and finite input range as the reflected sum. -/
theorem theta_sum_at_candidate (f : PTm 2) (N X i x : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (hq : Γ ⊢[PRAAx] Primes.prime (succ i)) (residue : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] sum (thetaBody f) N (rowData X i x) ≐ sum (primeThetaBody f) N (pairT (succ i) x) := by
  ipra_qsum_congr with [hi, hq, residue] using [subst_rowData, AnalyticNumberTheory.Fermat.subst_prime, subst_ap2]
  exact theta_body_at_candidate f (Syn.shift X) (Syn.shift i) (Syn.shift x) (var 0) hi hq residue

#print axioms character_at_candidate
#print axioms theta_sum_at_candidate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCandidateReadback
