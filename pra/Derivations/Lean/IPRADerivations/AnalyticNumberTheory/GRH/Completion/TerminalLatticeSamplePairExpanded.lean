import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairReduction

/-! Append one partner for every original address, preserving the
entire first block. The second block keeps the same order, so
the reverse lookup uses truncated subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_left append_right)
open TerminalGeneratorReadback (value)
open TerminalLatticeCyclic (scale_positive)
open TerminalLatticeSource (observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def partnerBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  partner (fstT a) (sndT a) (entry (fstT b) (var 0)) (sndT b)

def companions (F C L m : PTm n) :=
  sequence partnerBody (length L) (pairT (pairT F C) (pairT L m))

def expanded (F C L m : PTm n) := append L (companions F C L m)

ipra_subst companions
ipra_subst expanded

theorem expanded_size (F C L m : PTm n) :
    Γ ⊢[PRAAx] length (expanded F C L m) ≐ length L + length L :=
  (append_length _ _).eqTrans (congrAdd (.eqRefl _) (sequence_length _ _ _))

theorem expanded_first (F C L m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] entry (expanded F C L m) j ≐ entry L j := append_left hj

theorem expanded_second (F C L m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] entry (expanded F C L m) (length L+j) ≐ partner F C (entry L j) m := by
  have h : Γ ⊢[PRAAx] lt j (length (companions F C L m)) :=
    lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm hj
  refine (append_right h).eqTrans ((sequence_decode partnerBody (x := pairT (pairT F C) (pairT L m)) hj).eqTrans ?_)
  ipra_eval [partnerBody,subst_partner]

theorem offset (L j : PTm n) (hl : Γ ⊢[PRAAx] le (length L) j)
    (hj : Γ ⊢[PRAAx] lt j (length L+length L)) :
    Γ ⊢[PRAAx] lt (monus j (length L)) (length L) := by
  let a := monus j (length L)
  have h := lt_congr (eq_add_of_le hl) (.eqRefl _) hj
  have e : Γ ⊢[PRAAx] monus (succ a+length L) (length L+length L) ≐ zero :=
    (congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ (length L+a) ≐ succ a+length L)
      (.eqRefl _)).eqSymm.eqTrans h
  exact (monus_add_add _ _ _).eqSymm.eqTrans e

theorem in_pool (F L m N u j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] lt j (succ (fstT (pool F m (library L m N) u))) :=
  lt_congr (.eqRefl _) (congrSucc ((pool_size _ _ _ _).eqTrans (library_size _ _ _))).eqSymm
    (lt_of_lt_of_le hj (le_trans (le_add_right _ _) (le_trans (le_succ_self _) (le_succ_self _))))

theorem library_read (F L m N u i j P : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j (length L)) (e : Γ ⊢[PRAAx] entry L j ≐ P) :
    Γ ⊢[PRAAx] evaluation (pool F m (library L m N) u) m i j ≐ value P m (entry (observed F m u) i) := by
  have h := lt_congr (.eqRefl _) (congrSucc (pool_size _ _ _ _)) (in_pool F L m N u j hj)
  have b : Γ ⊢[PRAAx] entry (library L m N) j ≐ P := (append_left hj).eqTrans e
  unfold evaluation
  ipra_rw [pool_in_range F m (library L m N) u j h,b] using [TerminalGeneratorProjection.subst_target,subst_samples]
  exact unscaled _ _ _ _ i (scale_positive _ _ _) hi

#print axioms expanded_size
#print axioms expanded_first
#print axioms expanded_second
#print axioms offset
#print axioms in_pool
#print axioms library_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
