import Mathlib

def GapValid (G : Finset ℕ) : Prop :=
  0 ∉ G ∧
  ∀ a b : ℕ, a ∉ G → b ∉ G → a + b ∉ G

structure RankedStep
    (r : ℕ) (G H : Finset ℕ) (m f : ℕ) : Prop where
  mpos : 0 < m
  mnot : m ∉ G
  mmin : ∀ x : ℕ, 0 < x → x < m → x ∈ G
  domain : m + r ≤ G.card
  fmem : f ∈ G
  rank : (G.filter (fun z => f < z)).card = r
  transform : H = insert m (G.erase f)

theorem jiklim_general_step
    (n : ℕ)
    (G : ℕ → Finset ℕ)
    (m f : ℕ → ℕ)
    (hv : ∀ i ≤ n, GapValid (G i))
    (steps : ∀ i ≤ n,
      RankedStep (n + 1) (G i) (G (i + 1)) (m i) (f i)) :
    GapValid (G (n + 1)) := by
  sorry

theorem jiklim_general_stability
    (n N : ℕ)
    (G : ℕ → Finset ℕ)
    (m f : ℕ → ℕ)
    (steps : ∀ i < N,
      RankedStep (n + 1)
        (G i) (G (i + 1)) (m i) (f i))
    (hv0 : ∀ i ≤ n, GapValid (G i)) :
    ∀ j ≤ N, GapValid (G j) := by
  sorry

theorem jiklim_sharpness (t : ℕ) :
    ∃ (G : ℕ → Finset ℕ) (m f : ℕ → ℕ),
      (∀ i ≤ t, GapValid (G i)) ∧
      (∀ i ≤ t, RankedStep (t + 2)
        (G i) (G (i + 1)) (m i) (f i)) ∧
      ¬ GapValid (G (t + 1)) := by
  sorry

def KthStep (k : ℕ) (G H : Finset ℕ) : Prop :=
  ∃ m f : ℕ, RankedStep (k - 1) G H m f

theorem jiklim_orbit_criterion
    (k : ℕ) (hk : 2 ≤ k)
    (G : ℕ → Finset ℕ) (N : ℕ)
    (steps : ∀ i < N, KthStep k (G i) (G (i + 1))) :
    (∀ i ≤ N, GapValid (G i)) ↔
      (∀ i ≤ N, i ≤ k - 2 → GapValid (G i)) := by
  sorry

def PrefixGuarantee (k b : ℕ) : Prop :=
  ∀ (G : ℕ → Finset ℕ) (N : ℕ),
    (∀ i < N, KthStep k (G i) (G (i + 1))) →
    (∀ i ≤ N, i ≤ b → GapValid (G i)) →
    ∀ i ≤ N, GapValid (G i)

theorem jiklim_optimal_threshold (k b : ℕ) (hk : 2 ≤ k) :
    PrefixGuarantee k b ↔ k - 2 ≤ b := by
  sorry
