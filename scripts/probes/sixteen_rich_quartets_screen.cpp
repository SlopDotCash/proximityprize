// SPDX-License-Identifier: MIT OR Apache-2.0
// Exhaustive exclusion screen for sixteen-rich-quartets.md.
// A survivor is checked again over the certified 128-bit reference prime.
// The small prime alone is never used to assert a positive identity.
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Enable assertions
#endif
namespace balanced {
    using namespace std;
    using L=long long;
    const int p=65537;
    int mod(L a){
        a%=p;
        return a<0?a+p:a;
    }
    int pw(int x,int k){
        int y=1;
        for(;k;k>>=1,x=mod((L)x*x))if(k&1)y=mod((L)y*x);
        return y;
    }
    int xs[16],inv[p];
    using V=array<int,2>;
    V sub(V a,V b){
        return{
            mod(a[0]-b[0]),mod(a[1]-b[1])
        }
        ;
    }
    int determinant(V a,V b){
        return mod((L)a[0]*b[1]-(L)a[1]*b[0]);
    }
    int run(){
        for(int x=1;x<p;x++)inv[x]=pw(x,p-2);
        for(int i=0;i<16;i++)xs[i]=pw(3,4096*i);
        int q[16][16][16];
        for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int x=0;x<16;x++)q[i][j][x]=mod((L)(xs[x]-xs[i])*(xs[x]-xs[j]));
        long long trials=0,surv=0;
        int best=0;
        for(int b:{
            1,2,4,8
        }
        )for(int c=1;c<16;c++)if(c!=b)for(int d=c+1;d<16;d++)if(d!=b)for(int e=1;e<16;e++)if(e!=b&&e!=c&&e!=d)for(int f=e+1;f<16;f++)if(f!=b&&f!=c&&f!=d){
            int mask=(1<<0)|(1<<b)|(1<<c)|(1<<d)|(1<<e)|(1<<f);
            int D=mod((L)(xs[e]-xs[f])*q[0][b][e]%p*q[0][b][f]);
            int s=mod((L)q[c][d][e]*q[0][b][f]),t=mod((L)q[c][d][f]*q[0][b][e]);
            if(s==t){
                cout<<"degenerate "<<((1<<0)|(1<<b))<<' '<<((1<<c)|(1<<d))<<' '<<((1<<e)|(1<<f))<<'\n';
                continue;
            }
            V H[4][16]={
            }
            ;
            for(int x=0;x<16;x++){
                H[1][x]={
                    mod((L)q[0][b][x]*mod((L)s*(xs[x]-xs[f])-(L)t*(xs[x]-xs[e]))),mod((L)q[0][b][x]*mod((L)xs[e]*s%p*(xs[x]-xs[f])-(L)xs[f]*t%p*(xs[x]-xs[e])))
                }
                ;
                H[2][x]={
                    mod((L)D*q[c][d][x]),mod((L)D*q[c][d][x]%p*xs[x])
                }
                ;
            }
            for(int g=0;g<16;g++)if(!(mask>>g&1))for(int h=g+1;h<16;h++)if(!(mask>>h&1)){
                int mask2=mask|(1<<g)|(1<<h);
                for(int i=0;i<16;i++)if(!(mask2>>i&1))for(int j=i+1;j<16;j++)if(!(mask2>>j&1)){
                    trials++;
                    V yi,yj;
                    for(int v=0;v<2;v++){
                        yi[v]=mod((L)H[1][i][v]*inv[q[g][h][i]]);
                        yj[v]=mod((L)H[1][j][v]*inv[q[g][h][j]]);
                    }
                    vector<int>K;
                    for(int x=0;x<16;x++){
                        for(int v=0;v<2;v++)H[3][x][v]=mod((L)q[g][h][x]*inv[mod(xs[i]-xs[j])]%p*mod((L)yi[v]*(xs[x]-xs[j])-(L)yj[v]*(xs[x]-xs[i])));
                        if(!((mask2|(1<<i)|(1<<j))>>x&1)&&H[3][x]==H[2][x])K.push_back(x);
                    }
                    if(K.size()!=2)continue;
                    surv++;
                    cout<<"pattern "<<((1<<0)|(1<<b))<<' '<<((1<<c)|(1<<d))<<' '<<((1<<e)|(1<<f))<<' '<<((1<<g)|(1<<h))<<' '<<((1<<i)|(1<<j))<<' '<<((1<<K[0])|(1<<K[1]))<<'\n';
                    int mask3=mask2|(1<<i)|(1<<j)|(1<<K[0])|(1<<K[1]);
                    vector<int>P;
                    for(int x=0;x<16;x++)if(!(mask3>>x&1))P.push_back(x);
                    array<int,4>perm={
                        0,1,2,3
                    }
                    ;
                    do{
                        set<int>labels;
                        array<int,16>own;
                        for(int x=0;x<16;x++){
                            own[x]=-1;
                            for(int a=0;a<4;a++)for(int aa=a+1;aa<4;aa++)if(H[a][x]==H[aa][x])own[x]=a;
                        }
                        for(int t=0;t<4;t++)own[P[t]]=perm[t];
                        for(int x=0;x<16;x++){
                            assert(own[x]>=0);
                            for(int a=0;a<4;a++){
                                V v=sub(H[own[x]][x],H[a][x]);
                                if(v!=V{
                                }
                                )labels.insert(v[1]?mod(-(L)v[0]*inv[v[1]]):p);
                            }
                        }
                        if((int)labels.size()>best){
                            best=labels.size();
                            cout<<"best "<<best<<" edges "<<0<<','<<b<<' '<<c<<','<<d<<' '<<e<<','<<f<<' '<<g<<','<<h<<' '<<i<<','<<j<<' '<<K[0]<<','<<K[1]<<" private ";
                            for(int a:perm)cout<<a<<' ';
                            cout<<endl;
                        }
                    }
                    while(next_permutation(perm.begin(),perm.end()));
                }
            }
        }
        assert(trials==29874600 && surv==60 && best==22);
        cout<<"trials "<<trials<<" survivors "<<surv<<" best "<<best<<endl;
        return 0;
    }
}
namespace other_profiles {
    using namespace std;
    using L=long long;
    const int p=65537;
    int mod(L a){
        a%=p;
        return a<0?a+p:a;
    }
    int pw(int x,int k){
        int y=1;
        for(;k;k>>=1,x=mod((L)x*x))if(k&1)y=mod((L)y*x);
        return y;
    }
    int xs[16],inv[p];
    using V=array<int,2>;
    V sub(V a,V b){
        return{
            mod(a[0]-b[0]),mod(a[1]-b[1])
        }
        ;
    }
    int rel(int s,int a,int b){
        int t=0;
        for(int i=0;i<16;i++)if(s>>i&1)t|=1<<((a*i+b)%16);
        return t;
    }
    vector<int> el(int s){
        vector<int>v;
        for(int i=0;i<16;i++)if(s>>i&1)v.push_back(i);
        return v;
    }
    int van(int s,int j){
        int v=1;
        for(int i:el(s))v=mod((L)v*(xs[j]-xs[i]));
        return v;
    }
    int run(){
        for(int x=1;x<p;x++)inv[x]=pw(x,p-2);
        for(int i=0;i<16;i++)xs[i]=pw(3,4096*i);
        vector<int>trips,reps;
        for(int m=0;m<65536;m++)if(__builtin_popcount((unsigned)m)==3){
            trips.push_back(m);
            bool ok=true;
            for(int a=1;a<16;a+=2)for(int b=0;b<16;b++)if(rel(m,a,b)<m)ok=false;
            if(ok)reps.push_back(m);
        }
        long long tests=0,surv=0;
        int best=0;
        for(int A:reps){
            for(int b=0;b<16;b++)if(!(A>>b&1))for(int c=b+1;c<16;c++)if(!(A>>c&1)){
                int B=(1<<b)|(1<<c),AB=A|B;
                for(int r=0;r<16;r++)if(!(AB>>r&1)){
                    int mask=AB|(1<<r);
                    V H[4][16]={
                    }
                    ;
                    int scale=mod((L)van(A,r)*inv[van(B,r)]);
                    for(int x=0;x<16;x++){
                        H[1][x]={
                            van(A,x),0
                        }
                        ;
                        H[2][x]={
                            mod((L)scale*van(B,x)),mod((L)(xs[x]-xs[r])*van(B,x))
                        }
                        ;
                    }
                    for(int D:trips)if(!(D&mask)){
                        int m2=mask|D;
                        for(int e=0;e<16;e++)if(!(m2>>e&1)){
                            tests++;
                            V v;
                            int dinv=inv[van(D,e)];
                            for(int u=0;u<2;u++)v[u]=mod((L)(H[1][e][u]-H[2][e][u])*dinv);
                            int e13=0,e03=0,e23=0;
                            for(int x=0;x<16;x++){
                                for(int u=0;u<2;u++)H[3][x][u]=mod(H[2][x][u]+(L)v[u]*van(D,x));
                                if(H[3][x]==H[1][x])e13|=1<<x;
                                if(H[3][x]==H[0][x])e03|=1<<x;
                                if(H[3][x]==H[2][x])e23|=1<<x;
                            }
                            if(__builtin_popcount((unsigned)e13)!=2||__builtin_popcount((unsigned)e03)!=1||e23!=D||(e13&mask)||(e03&(mask|D|e13)))continue;
                            surv++;
                            array<int,16>own;
                            vector<int>P;
                            for(int x=0;x<16;x++){
                                own[x]=-1;
                                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(H[i][x]==H[j][x])own[x]=i;
                                if(own[x]<0)P.push_back(x);
                            }
                            assert(P.size()==4);
                            array<int,4>perm={
                                0,1,2,3
                            }
                            ;
                            int locbest=0;
                            do{
                                for(int i=0;i<4;i++)own[P[i]]=perm[i];
                                set<int>labels;
                                for(int x=0;x<16;x++)for(int h=0;h<4;h++){
                                    V v=sub(H[own[x]][x],H[h][x]);
                                    if(v!=V{
                                    }
                                    )labels.insert(v[1]?mod(-(L)v[0]*inv[v[1]]):p);
                                }
                                locbest=max(locbest,(int)labels.size());
                            }
                            while(next_permutation(perm.begin(),perm.end()));
                            best=max(best,locbest);
                            cout<<"pattern "<<A<<' '<<B<<' '<<(1<<r)<<' '<<e03<<' '<<e13<<' '<<D<<' '<<locbest<<'\n';
                        }
                    }
                }
            }
        }
        assert(tests==6486480 && surv==24 && best==18);
        cerr<<"321 tests "<<tests<<" survivors "<<surv<<" best "<<best<<endl;
// Four disjoint cubic locators in one pencil, required by profile (3,3,0).
        long long pencils=0;
        int maxfib=0;
        for(int A:reps)for(int B:trips)if(!(A&B)){
            int i=0,j=1;
            while(mod((L)van(A,i)*van(B,j)-(L)van(A,j)*van(B,i))==0){
                j++;
                if(j==16){
                    i++;
                    j=i+1;
                }
                assert(i<15);
            }
            int dd=inv[mod((L)van(A,i)*van(B,j)-(L)van(A,j)*van(B,i))];
            vector<int>fib={
                A,B
            }
            ;
            for(int C:trips)if(!(C&(A|B))){
                int a=mod(((L)van(C,i)*van(B,j)-(L)van(C,j)*van(B,i))*dd),b=mod(((L)van(A,i)*van(C,j)-(L)van(A,j)*van(C,i))*dd);
                bool ok=true;
                for(int x=0;x<16;x++)if(mod((L)a*van(A,x)+(L)b*van(B,x))!=van(C,x)){
                    ok=false;
                    break;
                }
                if(ok)fib.push_back(C);
            }
            maxfib=max(maxfib,(int)fib.size());
            if(fib.size()>=3){
                if(fib.size()>=4)pencils++;
                cout<<"pencil ";
                for(int m:fib)cout<<m<<' ';
                cout<<'\n';
            }
        }
        assert(pencils==0 && maxfib==3);
        cerr<<"330 pencils "<<pencils<<" maxfib "<<maxfib<<endl;
        return 0;
    }
}
int main(){
    balanced::run();
    other_profiles::run();
}
