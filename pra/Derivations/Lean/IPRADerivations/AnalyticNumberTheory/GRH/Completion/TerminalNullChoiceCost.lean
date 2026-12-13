import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoice

/-! Count the selected congruences with their column multiplicities.
The denominator q = p^e is cleared before either comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def sourceCount (a b M h : PTm k) := sourcePair h + h * sourceEntry a b M h
def partnerCount (a b M h : PTm k) := partnerPair a M h + h * partnerEntry b h
ipra_subst sourceCount
ipra_subst partnerCount

def singletonBody : PTm 2 := singleton (fstT (var 1)) (var 0) * entry (sndT (var 1)) (var 0)
def lowBody : PTm 2 := low (var 0) * entry (var 1) (var 0)
def boxBody : PTm 2 := var 0 * lowBody
def sourceBody : PTm 2 :=
  let z := var 1
  sourceCount (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (var 0) *
    entry (sndT (sndT (sndT z))) (var 0)
def partnerBody : PTm 2 :=
  let z := var 1
  partnerCount (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (var 0) *
    entry (sndT (sndT (sndT z))) (var 0)

def singletons (M K N : PTm k) := ap2 (sumF singletonBody) N (pairT M K)
def lowColumns (K N : PTm k) := ap2 (sumF lowBody) N K
def lowBoxes (K N : PTm k) := ap2 (sumF boxBody) N K
def sourceSum (a b M K N : PTm k) := ap2 (sumF sourceBody) N (pairT a (pairT b (pairT M K)))
def partnerSum (a b M K N : PTm k) := ap2 (sumF partnerBody) N (pairT a (pairT b (pairT M K)))

ipra_subst singletons
ipra_subst lowColumns
ipra_subst lowBoxes
ipra_subst sourceSum
ipra_subst partnerSum

theorem singleton_at (M K h : PTm k) :
    Γ ⊢[PRAAx] inst2 singletonBody h (pairT M K) ≐ singleton M h * entry K h := by
  ipra_eval [singletonBody]

theorem low_at (K h : PTm k) : inst2 lowBody h K = low h * entry K h := by
  simp only [lowBody, inst2, subst_low, subst_entry, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem box_at (K h : PTm k) : inst2 boxBody h K = h * (low h * entry K h) := by
  simp only [boxBody, lowBody, inst2, subst_low, subst_entry, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem source_at (a b M K h : PTm k) :
    Γ ⊢[PRAAx] inst2 sourceBody h (pairT a (pairT b (pairT M K))) ≐
      sourceCount a b M h * entry K h := by
  ipra_eval [sourceBody]

theorem partner_at (a b M K h : PTm k) :
    Γ ⊢[PRAAx] inst2 partnerBody h (pairT a (pairT b (pairT M K))) ≐
      partnerCount a b M h * entry K h := by
  ipra_eval [partnerBody]

private theorem singleton_height (M h : PTm k) :
    Γ ⊢[PRAAx] h * singleton M h ≐ singleton M h := by
  unfold singleton
  ipra_by_cases e : h ≐ one
  · ipra_rw [e,one_mul]
  · ipra_rw [eqb_of_ne e,zero_mul,mul_zero]

theorem source_sum (a b M K N : PTm k) :
    Γ ⊢[PRAAx] sourceSum a b M K N ≐
      a * singletons M K N + lowColumns K N + b * lowBoxes K N := by
  unfold sourceSum singletons lowColumns lowBoxes
  ipra_sum_lin on N [_hi]
  rw [low_at,box_at]
  ipra_rw [source_at,singleton_at]
  unfold sourceCount sourceEntry sourcePair
  ipra_rw [mul_add,← mul_assoc,singleton_height]
  ipra_ring

theorem partner_sum (a b M K N : PTm k) :
    Γ ⊢[PRAAx] partnerSum a b M K N ≐
      monus one a * (lowColumns K N + singletons M K N) + monus one b * lowBoxes K N := by
  unfold partnerSum singletons lowColumns lowBoxes
  ipra_sum_lin on N [_hi]
  rw [low_at,box_at]
  ipra_rw [partner_at,singleton_at]
  unfold partnerCount partnerEntry partnerPair
  ipra_ring

def oneAtSource (q M M' K K' N : PTm k) :=
  choose (singletons M K N) (q * (lowColumns K' N + singletons M' K' N))

def lowAtSource (q K K' N : PTm k) := choose (lowBoxes K N) (q * lowBoxes K' N)

def deduction (q M M' K K' N : PTm k) :=
  minimum (singletons M K N) (q * (lowColumns K' N + singletons M' K' N)) +
    lowColumns K N + minimum (lowBoxes K N) (q * lowBoxes K' N)

ipra_subst oneAtSource
ipra_subst lowAtSource
ipra_subst deduction

/-- The actual selected counts, summed with multiplicities, give the
cleared deduction for this edge. K, K' list columns by height. -/
theorem cost (q M M' K K' N : PTm k) :
    let a := oneAtSource q M M' K K' N
    let b := lowAtSource q K K' N
    Γ ⊢[PRAAx] sourceSum a b M K N + q * partnerSum a b M' K' N ≐
      deduction q M M' K K' N := by
  dsimp only
  unfold oneAtSource lowAtSource deduction
  ipra_rw [source_sum,partner_sum,
    ← choose_minimum (singletons M K N) (q * (lowColumns K' N + singletons M' K' N)),
    ← choose_minimum (lowBoxes K N) (q * lowBoxes K' N)]
  ipra_ring

#print axioms cost
#print axioms singleton_at
#print axioms low_at
#print axioms box_at
#print axioms source_at
#print axioms partner_at
#print axioms source_sum
#print axioms partner_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
