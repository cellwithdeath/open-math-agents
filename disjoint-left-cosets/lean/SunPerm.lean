import SunBase
namespace Sun316709
open Equiv.Perm
-- Zero-based lexicographic rank among even permutations on five letters.
def a5 : ℕ → alternatingGroup (Fin 5)
  | 0 => ⟨1, by simp⟩
  | 1 => ⟨Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 2 => ⟨Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 3 => ⟨Equiv.swap 1 2 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 4 => ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 5 => ⟨Equiv.swap 1 2 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 6 => ⟨Equiv.swap 1 3 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 7 => ⟨Equiv.swap 1 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 8 => ⟨Equiv.swap 1 3 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 9 => ⟨Equiv.swap 1 4 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 10 => ⟨Equiv.swap 1 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 11 => ⟨Equiv.swap 1 4 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 12 => ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 13 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 14 => ⟨Equiv.swap 0 1 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 15 => ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 16 => ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 17 => ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 18 => ⟨Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 19 => ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 20 => ⟨Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 21 => ⟨Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 22 => ⟨Equiv.swap 0 1 * Equiv.swap 1 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 23 => ⟨Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 24 => ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 25 => ⟨Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 26 => ⟨Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 27 => ⟨Equiv.swap 0 2 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 28 => ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 29 => ⟨Equiv.swap 0 2 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 30 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 31 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 32 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 33 => ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 34 => ⟨Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 35 => ⟨Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 36 => ⟨Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 37 => ⟨Equiv.swap 0 3 * Equiv.swap 1 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 38 => ⟨Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 39 => ⟨Equiv.swap 0 3 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 40 => ⟨Equiv.swap 0 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 41 => ⟨Equiv.swap 0 3 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 42 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 43 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 44 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 45 => ⟨Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 46 => ⟨Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 47 => ⟨Equiv.swap 0 3 * Equiv.swap 1 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 48 => ⟨Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 49 => ⟨Equiv.swap 0 4 * Equiv.swap 1 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 50 => ⟨Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 51 => ⟨Equiv.swap 0 4 * Equiv.swap 2 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 52 => ⟨Equiv.swap 0 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 53 => ⟨Equiv.swap 0 4 * Equiv.swap 2 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 54 => ⟨Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 55 => ⟨Equiv.swap 0 4 * Equiv.swap 1 2, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 56 => ⟨Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 57 => ⟨Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 58 => ⟨Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | 59 => ⟨Equiv.swap 0 4 * Equiv.swap 1 3, by simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap']; decide⟩
  | _ => 1
-- Zero-based lexicographic rank among permutations on three letters.
def s3 : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 0 2 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2
  | _ => 1
end Sun316709
