import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftHeights

/-! A pure monomial contraction is exactly a direction pairing,
coordinate by coordinate, at full lifted precision. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open HeckeColengthResidueAdd (sum_vector_at)
open private packed_zero_at from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lifted_pair_bound (p F S H e X Y i j m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] lt (entry (liftPairing p F S H e X Y i j m) l) (pw p (succ H)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  ipra_cases (zero_or_succ m) as [z,s] with [pos,hl]
  · ipra_rw [z,lift_pairing_zero] using [subst_entry,subst_liftPairing]
    exact lt_congr (packed_zero_at (pw p (succ H)) F l hl).eqSymm (.eqRefl _) pos
  ipra_rw [s,lift_pairing_next] using [subst_entry,subst_liftPairing]
  dsimp only [addTerm]
  ipra_rw [(lift_fields p F S H).andE₁,(lift_fields p F S H).andE₂]
    using [subst_entry,HeckeColengthResidueAdd.subst_sumVector]
  let z := liftPairing p F S H e X Y i j (pred m)
  let w := liftPairedTerm p F S H e X Y i j (pred m)
  exact lt_congr (sum_vector_at (pw p (succ H)) F z w l hl).eqSymm (.eqRefl _) (rem_lt _ _ pos)

theorem unit_scalar_coordinate (q F a X l : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ one) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] lt (entry X l) q) :
    Γ ⊢[PRAAx] entry (scalarVector q F a X) l ≐ entry X l := by
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [ha,one_mul]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)) h).andE₂

theorem point_contraction (p F S H e X Y h i j m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i h) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (couplingCoefficient p F S H (pointPowers h i (pw p e)) X Y h j m) l ≐
      entry (liftPairing p F S H e X Y i j m) l := by
  have d := point_degree h i (pw p e) hi
  have a := point_pure h i (pw p e) hi
  unfold couplingCoefficient liftWeighted
  ipra_rw [contraction_pure p F S H e X Y _ h i j m hp d a] using [subst_entry,subst_scalarVector]
  exact unit_scalar_coordinate (pw p (succ H)) F _ (liftPairing p F S H e X Y i j m) l (pure_multinomial_one _ _ _ _ a d) hl
    (lifted_pair_bound p F S H e X Y i j m l hp hl)

#print axioms lifted_pair_bound
#print axioms unit_scalar_coordinate
#print axioms point_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
