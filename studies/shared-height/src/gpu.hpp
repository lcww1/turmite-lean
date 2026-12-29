#include <vulkan/vulkan.h>
#define VK_OK(fn) require((fn)==VK_SUCCESS,#fn)
struct GPU {
    VkInstance instance; VkPhysicalDevice card=VK_NULL_HANDLE; VkDevice dev;
    VkQueue q; VkCommandPool pool; VkCommandBuffer cmd;
    VkDescriptorSetLayout layout; VkDescriptorPool descPool; VkDescriptorSet set;
    VkShaderModule shader; VkPipelineLayout pl; VkPipeline pipe;
    struct Buffer { VkBuffer buf; VkDeviceMemory mem; size_t bytes; void *data=nullptr; };
    Buffer b[3],io,copyBoard{};
    uint32_t n,w;
    Buffer alloc(size_t bytes,bool host) {
        Buffer a{}; a.bytes=bytes;
        VkBufferCreateInfo info{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
        info.size=bytes;info.usage=VK_BUFFER_USAGE_STORAGE_BUFFER_BIT|VK_BUFFER_USAGE_TRANSFER_SRC_BIT|VK_BUFFER_USAGE_TRANSFER_DST_BIT;
        VK_OK(vkCreateBuffer(dev,&info,nullptr,&a.buf));
        VkMemoryRequirements need;
        vkGetBufferMemoryRequirements(dev,a.buf,&need);
        VkPhysicalDeviceMemoryProperties props;vkGetPhysicalDeviceMemoryProperties(card,&props);
        uint32_t flags=host ? VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT : VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
        uint32_t t=0;
        for(;t<props.memoryTypeCount;++t)if((need.memoryTypeBits&(1u<<t)) && (props.memoryTypes[t].propertyFlags&flags)==flags && (!host || (props.memoryTypes[t].propertyFlags&VK_MEMORY_PROPERTY_HOST_CACHED_BIT))) break;
        require(t<props.memoryTypeCount,"no suitable memory");
        VkMemoryAllocateInfo ai{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};ai.allocationSize=need.size;ai.memoryTypeIndex=t;
        VK_OK(vkAllocateMemory(dev,&ai,nullptr,&a.mem)); VK_OK(vkBindBufferMemory(dev,a.buf,a.mem,0));
        if(host) VK_OK(vkMapMemory(dev,a.mem,0,bytes,0,&a.data));
        return a;
    }
    void begin() {
        VkCommandBufferBeginInfo i{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        i.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
        VK_OK(vkBeginCommandBuffer(cmd,&i));
        VkMemoryBarrier m{VK_STRUCTURE_TYPE_MEMORY_BARRIER};
        m.srcAccessMask=VK_ACCESS_MEMORY_WRITE_BIT;m.dstAccessMask=VK_ACCESS_MEMORY_READ_BIT|VK_ACCESS_MEMORY_WRITE_BIT;
        vkCmdPipelineBarrier(cmd,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,0,1,&m,0,nullptr,0,nullptr);
    }
    void submit() {
        VK_OK(vkEndCommandBuffer(cmd));VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};
        si.commandBufferCount=1;si.pCommandBuffers=&cmd;
        VK_OK(vkQueueSubmit(q,1,&si,VK_NULL_HANDLE));VK_OK(vkQueueWaitIdle(q));
    }
    GPU(uint32_t lanes,uint32_t width,const uint32_t *start):n(lanes),w(width) {
        VkApplicationInfo app{VK_STRUCTURE_TYPE_APPLICATION_INFO};app.apiVersion=VK_API_VERSION_1_1;
        VkInstanceCreateInfo ii{VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};ii.pApplicationInfo=&app;
        VK_OK(vkCreateInstance(&ii,nullptr,&instance)); uint32_t num=0;
        VK_OK(vkEnumeratePhysicalDevices(instance,&num,nullptr));std::vector<VkPhysicalDevice> cards(num);
        VK_OK(vkEnumeratePhysicalDevices(instance,&num,cards.data()));
        for(auto c:cards){ VkPhysicalDeviceProperties p;vkGetPhysicalDeviceProperties(c,&p);
            if(p.deviceType==VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU){
                std::cerr<<"device="<<p.deviceName<<"\n";card=c;
                require(size_t(n)*(w*w+16)<=p.limits.maxStorageBufferRange,"board buffer limit");break;}}
        require(card!=VK_NULL_HANDLE,"no discrete GPU");
        vkGetPhysicalDeviceQueueFamilyProperties(card,&num,nullptr);std::vector<VkQueueFamilyProperties> fam(num);
        vkGetPhysicalDeviceQueueFamilyProperties(card,&num,fam.data());uint32_t f=0;
        while(f<num && !(fam[f].queueFlags&VK_QUEUE_COMPUTE_BIT)) ++f;
        require(f<num,"compute queue");
        float priority=.5f;VkDeviceQueueCreateInfo qi{VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
        qi.queueFamilyIndex=f;qi.queueCount=1;qi.pQueuePriorities=&priority;
        VkDeviceCreateInfo di{VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};di.queueCreateInfoCount=1;di.pQueueCreateInfos=&qi;
        VK_OK(vkCreateDevice(card,&di,nullptr,&dev));vkGetDeviceQueue(dev,f,0,&q);
        VkCommandPoolCreateInfo ci{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};
        ci.queueFamilyIndex=f;ci.flags=VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
        VK_OK(vkCreateCommandPool(dev,&ci,nullptr,&pool));
        VkCommandBufferAllocateInfo cai{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};
        cai.commandPool=pool;cai.commandBufferCount=1;VK_OK(vkAllocateCommandBuffers(dev,&cai,&cmd));
        b[0]=alloc(size_t(n)*(w*w+16),false); b[1]=alloc(64,false);b[2]=alloc(size_t(n)*65*16,false);
        io=alloc(b[0].bytes+b[2].bytes,true);
        VkDescriptorSetLayoutBinding bind[3]{};
        for(uint32_t i=0;i<3;i++) bind[i]={i,VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,1,VK_SHADER_STAGE_COMPUTE_BIT,nullptr};
        VkDescriptorSetLayoutCreateInfo li{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};
        li.bindingCount=3;li.pBindings=bind;VK_OK(vkCreateDescriptorSetLayout(dev,&li,nullptr,&layout));
        VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,3};
        VkDescriptorPoolCreateInfo pi{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};pi.maxSets=1;pi.poolSizeCount=1;pi.pPoolSizes=&ps;
        VK_OK(vkCreateDescriptorPool(dev,&pi,nullptr,&descPool));
        VkDescriptorSetAllocateInfo sai{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};sai.descriptorPool=descPool;sai.descriptorSetCount=1;sai.pSetLayouts=&layout;
        VK_OK(vkAllocateDescriptorSets(dev,&sai,&set));
        for(uint32_t i=0;i<3;i++){
            VkDescriptorBufferInfo bi{b[i].buf,0,b[i].bytes};
            VkWriteDescriptorSet ds{VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET};ds.dstSet=set;ds.dstBinding=i;
            ds.descriptorCount=1;ds.descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;ds.pBufferInfo=&bi;
            vkUpdateDescriptorSets(dev,1,&ds,0,nullptr);
        }
        VkPushConstantRange pc{VK_SHADER_STAGE_COMPUTE_BIT,0,12};
        VkPipelineLayoutCreateInfo pli{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};pli.setLayoutCount=1;pli.pSetLayouts=&layout;
        pli.pushConstantRangeCount=1;pli.pPushConstantRanges=&pc;
        VK_OK(vkCreatePipelineLayout(dev,&pli,nullptr,&pl));
        std::ifstream file("bin/step.spv",std::ios::binary|std::ios::ate);
        require(file.good(),"shader"); size_t bytes=size_t(file.tellg());std::vector<uint32_t> code(bytes/4);
        file.seekg(0);file.read((char*)code.data(),bytes);require(file.good(),"read SPIR-V");
        VkShaderModuleCreateInfo mi{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};mi.codeSize=bytes;mi.pCode=code.data();
        VK_OK(vkCreateShaderModule(dev,&mi,nullptr,&shader));
        VkComputePipelineCreateInfo cp{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};cp.layout=pl;
        cp.stage.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;cp.stage.stage=VK_SHADER_STAGE_COMPUTE_BIT;cp.stage.module=shader;cp.stage.pName="main";
        VK_OK(vkCreateComputePipelines(dev,VK_NULL_HANDLE,1,&cp,nullptr,&pipe));
        memcpy(io.data,start,b[0].bytes);begin();
        VkBufferCopy copy{0,0,b[0].bytes};vkCmdCopyBuffer(cmd,io.buf,b[0].buf,1,&copy);
        for(int k=1;k<=2;k++)vkCmdFillBuffer(cmd,b[k].buf,0,VK_WHOLE_SIZE,0);
        submit();
    }
    void advance(uint32_t batch) {
        uint32_t params[]={n,w,batch};begin();
        vkCmdBindPipeline(cmd,VK_PIPELINE_BIND_POINT_COMPUTE,pipe);
        vkCmdBindDescriptorSets(cmd,VK_PIPELINE_BIND_POINT_COMPUTE,pl,0,1,&set,0,nullptr);
        vkCmdPushConstants(cmd,pl,VK_SHADER_STAGE_COMPUTE_BIT,0,12,params);
        vkCmdDispatch(cmd,(n+31)/32,1,1);submit();
    }
    void read(uint32_t *s,uint32_t *r) {
        begin();VkBufferCopy a{0,0,b[0].bytes},c{0,b[0].bytes,b[2].bytes};
        vkCmdCopyBuffer(cmd,b[0].buf,io.buf,1,&a);vkCmdCopyBuffer(cmd,b[2].buf,io.buf,1,&c);submit();
        memcpy(s,io.data,b[0].bytes);memcpy(r,(char*)io.data+b[0].bytes,b[2].bytes);
    }
    const uint32_t *full() {
        if(!copyBoard.data)copyBoard=alloc(b[1].bytes,true);
        begin();VkBufferCopy a{0,0,b[1].bytes};vkCmdCopyBuffer(cmd,b[1].buf,copyBoard.buf,1,&a);submit();
        return (const uint32_t*)copyBoard.data;
    }
    ~GPU(){
        for(auto a:{b[0],b[1],b[2],io,copyBoard})if(a.buf){
            if(a.data)vkUnmapMemory(dev,a.mem);
            vkDestroyBuffer(dev,a.buf,nullptr);vkFreeMemory(dev,a.mem,nullptr);
        }
        vkDestroyPipeline(dev,pipe,nullptr);vkDestroyShaderModule(dev,shader,nullptr);
        vkDestroyPipelineLayout(dev,pl,nullptr);vkDestroyDescriptorPool(dev,descPool,nullptr);
        vkDestroyDescriptorSetLayout(dev,layout,nullptr);vkDestroyCommandPool(dev,pool,nullptr);
        vkDestroyDevice(dev,nullptr);vkDestroyInstance(instance,nullptr);
    }
};
