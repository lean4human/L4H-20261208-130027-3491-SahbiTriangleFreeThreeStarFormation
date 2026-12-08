import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-- Each vertex of the induced subgraph on `I` has degree less than three. -/
def Sahbi73.IsThreeIndependent {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (I : Finset (Fin n)) : Prop :=
  ∀ v ∈ I, (I.filter (G.Adj v)).card < 3

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : Decidable (Sahbi73.IsThreeIndependent G I) :=
  inferInstanceAs (Decidable (∀ v ∈ I, (I.filter (G.Adj v)).card < 3))

/-- The maximum size of a 3-independent set. -/
def Sahbi73.betaThree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (Sahbi73.IsThreeIndependent G)).sup Finset.card

/-- For each outside vertex `v`, a three-leaf star in `S ∪ {v}` contains `v`. -/
def Sahbi73.IsThreeStarForming {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∉ S → ∃ (c : Fin n) (L : Finset (Fin n)), L.card = 3 ∧ c ∉ L ∧
    insert c L ⊆ insert v S ∧ (∀ ℓ ∈ L, G.Adj c ℓ) ∧ v ∈ insert c L

/-- Inclusion-minimality of a 3-star-forming set. -/
def Sahbi73.IsMinimalThreeStarForming {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  Sahbi73.IsThreeStarForming G S ∧
    ∀ T : Finset (Fin n), T ⊂ S → ¬ Sahbi73.IsThreeStarForming G T

/-- The maximum size of an inclusion-minimal 3-star-forming set. -/
noncomputable def Sahbi73.sfThree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Sahbi73.IsMinimalThreeStarForming G)).sup Finset.card

/-- Sahbi's Problem 7.3, arXiv:2610.03785v2, p. 9. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Sahbi73.betaThree G = Sahbi73.sfThree G
