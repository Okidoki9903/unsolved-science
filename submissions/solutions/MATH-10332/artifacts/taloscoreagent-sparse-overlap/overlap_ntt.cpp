// Exact linear, non-circular cross-correlation using NTTs and Chinese remaindering.
// Build: c++ -O3 -std=c++17 overlap_ntt.cpp -o overlap_ntt
// Input: N D, followed by N integer values q. See verify_overlap.py for JSON input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = unsigned __int128;

U32 mod_pow(U64 value, U32 power, U32 prime) {
    U64 result = 1;
    while (power) {
        if (power & 1) result = result * value % prime;
        value = value * value % prime;
        power >>= 1;
    }
    return static_cast<U32>(result);
}

bool is_prime(U32 x) {
    for (U32 d = 2; U64(d)*d <= x; ++d)
        if (x % d == 0) return false;
    return x >= 2;
}

// The order of 'root' divides the power-of-two length. The half-power test
// establishes that the order is exactly that length.
U32 root_of_order(int length, U32 prime) {
    if (!is_prime(prime) || (prime-1)%length) throw std::runtime_error("bad modulus");
    for (U32 base=2; base<prime; ++base) {
        U32 root=mod_pow(base, (prime-1)/length, prime);
        if (mod_pow(root, length/2, prime)==prime-1 && mod_pow(root, length, prime)==1)
            return root;
    }
    throw std::runtime_error("missing root");
}

void ntt(std::vector<U32>& a, U32 root, U32 prime, bool inverse) {
    int n = static_cast<int>(a.size());
    for (int i=1, j=0; i<n; ++i) {
        int bit = n >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i<j) std::swap(a[i],a[j]);
    }
    if (inverse) root = mod_pow(root, prime-2, prime);
    for (int width=2; width<=n; width*=2) {
        U32 step = mod_pow(root,n/width,prime);
        for (int start=0; start<n; start+=width) {
            U64 w=1;
            for (int j=0; j<width/2; ++j) {
                U32 u=a[start+j], v=w*a[start+j+width/2]%prime;
                // Both primes and sums here are below 2^31 and 2^32 respectively.
                U32 sum=u+v;
                a[start+j] = sum>=prime ? sum-prime : sum;
                a[start+j+width/2] = u>=v ? u-v : (prime-v)+u;
                w=w*step%prime;
            }
        }
    }
    if (inverse) {
        U32 scale=mod_pow(n,prime-2,prime);
        for (U32& item:a) item=U64(item)*scale%prime;
    }
}

std::string decimal(U128 x) {
    if (!x) return "0";
    std::string out;
    while (x) {out.push_back('0'+x%10); x/=10;}
    std::reverse(out.begin(),out.end());
    return out;
}

int main(){
    int n=0; U64 denominator=0;
    if (!(std::cin >> n >> denominator) || n<1 || n>(1<<19) || denominator==0 || denominator>10000000000000000ULL)
        throw std::runtime_error("expected 1 <= N <= 524288 and 1 <= D <= 10^16");
    std::vector<U64> q(n);
    U128 total=0;
    for(U64& value:q){
        if (!(std::cin >> value) || value>denominator) throw std::runtime_error("invalid coefficient");
        total += value;
    }
    if (2*total != U128(n)*denominator) throw std::runtime_error("mass is not one half");
    int length=2;
    while(length<2*n-1) length*=2;
    constexpr std::array<U32,4> primes={2130706433u,2114977793u,2113929217u,2099249153u};
    U128 product=1;
    std::vector<U128> exact(2*n-1,0);
    for(U32 prime:primes){
        U32 root=root_of_order(length,prime);
        std::vector<U32> a(length), b(length);
        for(int i=0;i<n;++i){a[n-1-i]=q[i]%prime;b[i]=(denominator-q[i])%prime;}
        ntt(a,root,prime,false);ntt(b,root,prime,false);
        for(int i=0;i<length;++i)a[i]=U64(a[i])*b[i]%prime;
        ntt(a,root,prime,true);
        U32 inverse=mod_pow(product%prime,prime-2,prime);
        for(int k=0;k<2*n-1;++k){
            U32 x=exact[k]%prime;
            U32 residue = a[k]>=x ? a[k]-x : (prime-x)+a[k];
            exact[k] += product*(U64(residue)*inverse%prime);
        }
        product*=prime;
    }
    U128 bound=total*denominator;
    if (product<=bound) throw std::runtime_error("insufficient CRT range");
    for (U128 value:exact) if (value>bound) throw std::runtime_error("CRT value exceeds proven bound");
    auto best=std::max_element(exact.begin(),exact.end());
    int shift=int(best-exact.begin())-(n-1);
    for(int s: {-n+1,-n/2,-1,0,1,n/2,n-1,shift}){
        if (s <= -n || s >= n) continue;
        U128 direct=0;
        for(int i=std::max(0,-s);i<std::min(n,n-s);++i) direct+=U128(q[i])*(denominator-q[i+s]);
        if(exact[n-1+s]!=direct)throw std::runtime_error("direct endpoint/peak test failed");
    }
    std::cout << decimal(*best) << " " << shift << " " << std::count(exact.begin(),exact.end(),*best)
              << " " << decimal(product) << " " << exact.size() << "\n";
}
