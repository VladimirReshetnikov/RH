import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSigned

/-! The sample pool has one address after the last index of the
library. Since the sequence decoder stores a reverse list and
uses truncated subtraction, this address repeats the final
signed integer. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append_length entry_congr)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem library_size (L m N : PTm n) :
    Γ ⊢[PRAAx] length (library L m N) ≐ succ (length L + pairT N N) :=
  (append_length L (sequence libraryBody (succ (pairT N N)) m)).eqTrans
    ((congrAdd (.eqRefl _) (sequence_length _ _ _)).eqTrans (add_succ _ _))

theorem pool_size (F m L u : PTm n) :
    Γ ⊢[PRAAx] fstT (pool F m L u) ≐ length L := fst_pair _ _

theorem pool_in_range (F m L u j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (length L))) :
    Γ ⊢[PRAAx] get (pool F m L u) j ≐ samples F (entry L j) m u := by
  have r := rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _)) hj
  ipra_rw [pool_at F m L u j, r] using [subst_samples]

theorem boundary_entry (L j : PTm n) (h : Γ ⊢[PRAAx] length L ≐ succ j) :
    Γ ⊢[PRAAx] entry L (length L) ≐ entry L j := by
  have left : Γ ⊢[PRAAx] monus (length L) (succ (length L)) ≐ zero := le_succ_self _
  have right : Γ ⊢[PRAAx] monus (length L) (succ j) ≐ zero :=
    (congrMonus h (.eqRefl _)).eqTrans (monus_self _)
  exact congrFst (congrAp2 _ (left.eqTrans right.eqSymm) (.eqRefl _))

theorem boundary_value (F m L N u i : PTm n) :
    let C := library L m N
    let W := pool F m C u
    Γ ⊢[PRAAx] evaluation W m i (length C) ≐ evaluation W m i (length L + pairT N N) := by
  intro C W
  have h := library_size (Γ := Γ) L m N
  have hk : Γ ⊢[PRAAx] lt (length L + pairT N N) (length C) :=
    lt_congr (.eqRefl _) h.eqSymm (le_refl _)
  refine target_congr _ _ ?_
  unfold W
  ipra_rw [pool_in_range F m C u _ (le_refl _),pool_in_range F m C u _ (lt_of_lt_of_le hk (le_succ_self _)),
    boundary_entry C _ h] using [subst_samples]

#print axioms library_size
#print axioms pool_size
#print axioms pool_in_range
#print axioms boundary_entry
#print axioms boundary_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
