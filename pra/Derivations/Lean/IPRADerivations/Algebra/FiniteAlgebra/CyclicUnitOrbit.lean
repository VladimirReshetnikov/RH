import IPRADerivations.Algebra.FiniteAlgebra.CyclicDualDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueMasks
import IPRADerivations.Core.EuclidLemma

/-! # Sums of unit dilations in a rational cyclic algebra

One scalar program reads the entries of A times the orbit sum of Y.
Taking A to be the basis vector at zero reads the orbit itself. Reindexing
by a unit preserves every entry up to the same permutation of its index.
At index zero the count of terms is Euler's totient. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicUnitOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks (unitMask subst_unitMask)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open CyclicRing (times reduce subst_reduce reduce_at reduce_product product_eq ofVector of_reduce)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_zero_left multiply_one_left multiply_recode_right)
open RationalFiniteSum (sum term)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedInteger (natCode subst_natCode natCode_congr)
open RationalSumConstants (sum_nat_codes)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalUnitPermutation (sum_eq_of_unit)
open private weighted_product_coord_summand_at from
  IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
open private translate_index from
  IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueTranslation

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i u w : PTm n}

def mask : PTm 2 := natCode (unitMask (fstT (var 1)) (var 0))

def action : PTm 2 := dilate (fstT (var 1)) (var 0) (sndT (var 1))

def raw (N Y : PTm n) :=
  rationalVectorSum (weightedVectorSummand mask action) N N (pairT N (pairT N Y))
ipra_subst raw [subst_rationalVectorSum,subst_pairT]

def orbit (N Y : PTm n) := reduce N (raw N Y)
ipra_subst orbit [subst_reduce,subst_raw]

def body := weightedProductCoordSummand mask action

def payload (N A Y i : PTm n) := productCoordData (cyclicTensor N) N A i (pairT N Y)
ipra_subst payload [subst_productCoordData,subst_cyclicTensor,subst_pairT]

def trace (N Y : PTm n) := multiply (natCode N) (entry Y zero)
ipra_subst trace [subst_multiply,subst_natCode,subst_entry]

private theorem mask_at (N Y u : PTm n) :
    Γ ⊢[PRAAx] inst2 mask u (pairT N Y) ≐ natCode (unitMask N u) := by
  ipra_eval [mask,subst_natCode,subst_unitMask]

private theorem action_at (N Y u : PTm n) :
    Γ ⊢[PRAAx] inst2 action u (pairT N Y) ≐ dilate N u Y := by
  ipra_eval [action,subst_dilate]

theorem body_at (A Y u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 body u (payload N A Y i) ≐
      multiply (natCode (unitMask N u)) (entry (times N A (dilate N u Y)) i) := by
  refine (weighted_product_coord_summand_at mask action (cyclicTensor N) N A i
    (pairT N Y) u).eqTrans (multiply_congr (mask_at N Y u) ?_)
  refine Prf.eqTrans ?_ (rational_product_at (cyclicTensor N) N A (dilate N u Y) i hi).eqSymm
  ipra_congr_app rationalCoordinate [.eqRefl (cyclicTensor N),.eqRefl N,.eqRefl A,
    action_at N Y u,.eqRefl i] using [subst_rationalCoordinate]

theorem body_unit (A Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    Γ ⊢[PRAAx] inst2 body u (payload N A Y i) ≐ entry (times N A (dilate N u Y)) i :=
  ipra_chain [body_at A Y u hi,multiply_congr (natCode_congr (eqb_of_eq hu)) (.eqRefl _),
    multiply_one_left _, ← reduce_at (times N A (dilate N u Y)) hi,
    entry_congr (reduce_product _ _ _ _) (.eqRefl i)]

theorem body_off (A Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one)) :
    Γ ⊢[PRAAx] inst2 body u (payload N A Y i) ≐ scalarZero :=
  ipra_chain [body_at A Y u hi,multiply_congr (natCode_congr (eqb_of_ne off)) (.eqRefl _),
    multiply_zero_left _]

private theorem raw_product (A Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (times N A (raw N Y)) i ≐ sum body N (payload N A Y i) :=
  rational_product_linear_comb_at mask action (cyclicTensor N) N A N (pairT N Y) i hi

theorem product_sum (A Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (times N A (orbit N Y)) i ≐ sum body N (payload N A Y i) :=
  (entry_congr (product_eq Γ N (congrArg (ofVector Γ N A * ·) (of_reduce Γ N (raw N Y))))
    (.eqRefl i)).eqTrans (raw_product A Y hi)

theorem orbit_at (Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (orbit N Y) i ≐ sum body N (payload N (rationalBasis N zero) Y i) :=
  raw_product (rationalBasis N zero) Y hi

private theorem basis_term (Y u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 body u (payload N (rationalBasis N zero) Y i) ≐
      multiply (natCode (unitMask N u)) (entry (dilate N u Y) i) :=
  ipra_chain [body_at (rationalBasis N zero) Y u hi,
    multiply_congr (.eqRefl _) (reduce_at (dilate N u Y) hi),multiply_recode_right _ _]

theorem basis_at (Y u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 body u (payload N (rationalBasis N zero) Y i) ≐
      multiply (natCode (unitMask N u)) (entry Y (rem (u*i) N)) :=
  (basis_term Y u hi).eqTrans (multiply_congr (.eqRefl _) (dilate_at u Y hi))

theorem orbit_unit_at (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N)
    (hw : Γ ⊢[PRAAx] gcd w N ≐ one) :
    Γ ⊢[PRAAx] entry (orbit N Y) (rem (w*i) N) ≐ entry (orbit N Y) i := by
  have hr := (div_mod_at (x := w*i) (Common.pos_of_two_le hn)).andE₂
  refine (orbit_at Y hr).eqTrans ((sum_eq_of_unit body body N w
    (payload N (rationalBasis N zero) Y i) (payload N (rationalBasis N zero) Y (rem (w*i) N))
    hn hw ?_).eqSymm.eqTrans (orbit_at Y hi).eqSymm)
  ipra_bind v _hv with [hn,hi,hw,hr] shifting [N,Y,i,w] using
    [subst_payload,subst_rationalBasis,rem,↓Gcd.subst_gcd]
  have hg := (Gcd.gcd_rem (w'*v) N').eqTrans (Gcd.gcd_mul_of_coprime v hw)
  exact ipra_chain [basis_at Y' (rem (w'*v) N') hi,
    multiply_congr (natCode_congr (Common.congrEqb hg (.eqRefl one)))
      (entry_congr (.eqRefl Y') (translate_index w' v i' hn).eqSymm),
    ← basis_at Y' v hr]

private theorem tot_term (N u : PTm n) :
    term (natCode totBody) u N = natCode (unitMask N u) := by
  change Syn.subst ![u,N] (natCode totBody) = _
  rw [subst_natCode]
  exact congrArg natCode (inst2_tot u N)

private theorem scaled_tot (N Y u : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledBody (natCode totBody)) u (pairT (entry Y zero) N) ≐
      multiply (entry Y zero) (natCode (unitMask N u)) := by
  have e := scaled_term (Γ := Γ) (natCode totBody) u (entry Y zero) N
  rw [tot_term] at e
  exact e

theorem orbit_zero (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] entry (orbit N Y) zero ≐ multiply (natCode (phi N)) (entry Y zero) := by
  have hp := le_trans Common.one_le_two hn
  refine (orbit_at Y (i := zero) hp).eqTrans ((rational_sum_congr_bounded body
    (scaledBody (natCode totBody)) N _ (pairT (entry Y zero) N) ?_).eqTrans ?_)
  · ipra_bind v _hv with [hn,hp] shifting [N,Y] using
      [subst_payload,subst_rationalBasis,subst_pairT,subst_entry]
    exact ipra_chain [basis_term Y' v (i := zero) hp,
      multiply_congr (.eqRefl _) (dilate_at_zero v Y' hn),multiply_commutative _ _,
      ← scaled_tot N' Y' v]
  · exact ipra_chain [sum_homogeneous (natCode totBody) N (entry Y zero) N,
      multiply_congr (.eqRefl _) (sum_nat_codes totBody N N),multiply_commutative _ _]

#print axioms body_at
#print axioms body_unit
#print axioms body_off
#print axioms product_sum
#print axioms orbit_at
#print axioms basis_at
#print axioms orbit_unit_at
#print axioms orbit_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicUnitOrbit
