import IPRADerivations.Algebra.FiniteAlgebra.CyclicAssociativity
import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialExchange
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialEndpoint

/-! # The initial correction in a rotated binomial recurrence

Along the antidiagonal i + j = m the second index j is positive
until the last term. The correction at j = 0 therefore enters with
binomial weight one, including when m itself is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalBinomial (transform_endpoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d k c : PTm n}

def back (d k c : PTm n) := rem (monus d k + c) d
ipra_subst back [rem,subst_ap2]

theorem back_lt (k : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] lt (back d k c) d :=
  rotation_index d (monus d k) c hc

theorem coord_phase (X Y : PTm n) (hk : Γ ⊢[PRAAx] lt k d) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] coord d X (phaseVector d k Y) c ≐ coord d X Y (back d k c) := by
  have hb := back_lt k hc
  exact ipra_chain [
    ← rational_product_at (cyclicTensor d) d X (phaseVector d k Y) c hc,
    entry_congr (.eqRefl _) (rotation_preimage d k c hk hc).eqSymm,
    cyclic_product_rotation d k X Y (back d k c) hk hb,
    rational_product_at (cyclicTensor d) d X Y (back d k c) hb]

def forward (f : PTm 2) (d k m x : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ le (var 0) (Syn.shift m) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ phaseVector (Syn.shift d) (Syn.shift k)
      (binomialVector f (Syn.shift d) (var 0) (Syn.shift x)))
ipra_subst forward [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_phaseVector,subst_binomialVector]

theorem forward_at {f : PTm 2} {m x i : PTm n} (h : Γ ⊢[PRAAx] forward f d k m x)
    (hi : Γ ⊢[PRAAx] le one i) (hb : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 f i x ≐ phaseVector d k (binomialVector f d i x) := by
  ipra_elim h at i with [hi,hb] using [forward,subst_inst2,subst_phaseVector,subst_binomialVector]

private theorem diagonal_end (f g : PTm 2) (d c m x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal f g) m (pairT m (args d c x y)) ≐
      coord d (inst2 f m x) (inst2 g zero y) c :=
  (diagonal_at f g d c m x y m).eqTrans
    (coord_congr (.eqRefl _) (congrInst2 g (monus_self m) (.eqRefl y)))

theorem product_seed (f g : PTm 2) (m x y E : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] forward f d k m x)
    (seed : Γ ⊢[PRAAx] inst2 f zero x ≐ rationalAdd d E (phaseVector d k (binomialVector f d zero x))) :
    Γ ⊢[PRAAx] product g f d c m y x ≐ add (coord d (inst2 g m y) E c)
      (product g (translate f) d (back d k c) m y (pairT d x)) := by
  refine transform_endpoint (diagonal g f) (diagonal g (translate f)) m
    (pairT m (args d c y x)) (pairT m (args d (back d k c) y (pairT d x))) _ ?_ ?_
  · ipra_bind i hi with [hk,hc,h] shifting [d,k,c,m,x,y] using
      [subst_pairT,subst_args,subst_back,subst_forward]
    have step := forward_at h (Common.one_le_monus_of_lt i m' hi) (Common.monus_le_self m' i)
    exact ipra_chain [
      diagonal_at g f d' c' m' y' x' i,
      coord_congr (.eqRefl _) step,
      coord_phase _ _ hk hc,
      ← coord_congr (.eqRefl _) (translate_at f d' (monus m' i) x'),
      ← diagonal_at g (translate f) d' (back d' k' c') m' y' (pairT d' x') i]
  · exact ipra_chain [
      diagonal_end g f d c m y x,
      coord_congr (.eqRefl _) seed,
      rational_coordinate_add_right (cyclicTensor d) d (inst2 g m y) E _ c,
      add_congr (.eqRefl _) (coord_phase _ _ hk hc),
      ← add_congr (.eqRefl _) ((diagonal_end g (translate f) d (back d k c) m y (pairT d x)).eqTrans
        (coord_congr (.eqRefl _) (translate_at f d zero x)))]

#print axioms back_lt
#print axioms coord_phase
#print axioms subst_forward
#print axioms forward_at
#print axioms product_seed

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial
