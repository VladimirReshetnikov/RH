import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBasisPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFillFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSelf

/-! # From scalar conjugacy to the filled reference comparison

The common list height bounds every scalar sample. Test just the
distance from its designated partner. The dictionary is explicit so
that arithmetic tests can use the same addresses as the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 11200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open RationalConstantMatrix (segment)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorReference (referenceClasses)
open TerminalTraceGram (Data)

section

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F L m u D i R : PTm n}

def partnerDistances (W D m i R : PTm n) :=
  Fm.all (lt (var 0) (succ (fstT (Syn.shift W))) ⟶
    distanceBounded
      (point (evaluation (Syn.shift W) (Syn.shift m) (Syn.shift i)
        (get (redirect (Syn.shift W) (Syn.shift D)) (var 0))))
      (evaluation (Syn.shift W) (Syn.shift m) (Syn.shift i) (var 0)) one (Syn.shift R))

ipra_subst partnerDistances [Syn.subst_shift,Syn.shift_subst,subst_distanceBounded,subst_point,
  subst_evaluation,subst_get,subst_redirect]

theorem paired_of_distances (hi : Γ ⊢[PRAAx] lt i m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (p : Γ ⊢[PRAAx] partnerDistances (pool F m L u) D m i R) :
    Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i one (limit F m L) R := by
  unfold pairedPool
  ipra_enter [hj] with [hi,rank,p] using [subst_pairedSample,subst_pool,subst_partnerDistances,
    subst_limit,TerminalEulerRank.subst_test]
  ipra_scope j sh Δ shifting [F,m,L,u,i]
  ipra_specialize p at j as e with [hj] using [partnerDistances,subst_distanceBounded,subst_point,
    subst_evaluation,subst_get,subst_redirect]
  exact .andI e (evaluation_bound F' m' L' u' i' j hi rank)

/-- Only the number of addresses enters the packet program. -/
theorem mirror_shape (F m L u D P c k N G X r T : PTm n)
    (size : Γ ⊢[PRAAx] length L ≐ T) :
    Γ ⊢[PRAAx] reflectedPackets (pool F m L u) D P c k N G X r ≐
      reflectedPackets (pairT T zero) D P c k N G X r := by
  have h : Γ ⊢[PRAAx] fstT (pool F m L u) ≐ length L := fst_pair _ _
  unfold reflectedPackets redirect RationalAddressMap.redirect
  ipra_rw [h.eqTrans size,fst_pair T zero] using [GaussianRationalFiberVandermonde.subst_table]

private theorem fit_swap {W A A' o m i c N k G X r T J R : PTm n}
    (eq : Γ ⊢[PRAAx] A ≐ A')
    (h : Γ ⊢[PRAAx] fits true (addressTable W (basisPackets A c k X r o) m i c N k G X r)
      T (N*c) k J R) :
    Γ ⊢[PRAAx] fits true (addressTable W (basisPackets A' c k X r o) m i c N k G X r)
      T (N*c) k J R := by
  ipra_rw [← eq] using [subst_fits,subst_addressTable,subst_basisPackets]
  exact h

#print axioms paired_of_distances
#print axioms mirror_shape

end

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r o u i D T : PTm 1)

def mirrorTrace : Data 1 :=
  { a with
    conjugate := reflectedPackets (pairT T zero) D a.original a.classes a.columns
      a.coordinates a.group a.support r }

def gridPartners (R : PTm 1) :=
  partnerDistances (pool a.generator a.degree L u) D a.degree i
    (pairedPrecision (limit a.generator a.degree L) a.group a.support R)

theorem mirror_discrepancy (Y K R : PTm 1) (size : Γ ⊢[PRAAx] length L ≐ T)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hx : Γ ⊢[PRAAx] le one a.support)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hn : Γ ⊢[PRAAx] le one a.coordinates)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test a.generator a.degree)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y a.support r (pred a.degree)))
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (p : Γ ⊢[PRAAx] gridPartners a L u i D R) (hR : Γ ⊢[PRAAx] le one R) :
    let b := (mirrorTrace a r D T).withBasis r o
    Γ ⊢[PRAAx] discrepancy (compile b L r u) r i (a.coordinates*(K*one)) R := by
  intro b
  let W := pool a.generator a.degree L u
  let P := reflectedPackets (pairT T zero) D a.original a.classes a.columns a.coordinates a.group a.support r
  let z := fun A => referenceClasses
    (family W (basisPackets A a.classes a.columns a.support r o) a.classes a.coordinates a.columns
      a.group a.support r)
    a.degree i a.classes a.coordinates a.columns a.group a.support r
  have paired := paired_of_distances (L := L) (u := u) (D := D)
    (R := pairedPrecision (limit a.generator a.degree L) a.group a.support R) hi rank p
  have fit := reflected_fit a.generator u a.original a.classes a.coordinates hi hr hx stored paired hR
  have fit := fit_swap (mirror_shape a.generator a.degree L u D a.original a.classes a.columns
    a.coordinates a.group a.support r T size) fit
  unfold addressTable at fit
  have h := fill_fit a.filling (z P) (z a.original) a.classes a.rows a.coordinates a.columns
    one R K hb hn hR hf fit
  simpa only [z,P,W,b,discrepancy,rightAt,tableAt,TerminalGeneratorSide.reference,compile,
    Data.withBasis,mirrorTrace] using h

#print axioms mirror_discrepancy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
